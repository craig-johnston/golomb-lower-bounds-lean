import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211061 : CertTree := (.conflictDup 3 5 7 10)
theorem t211061_ok : checkTreeNode 12 85 18 [1,5,9,17,4,8,16,3,7,11,2] [] [] t211061 = true := by
  decide +kernel
def t211060 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211060_ok : checkTreeNode 12 85 18 [1,5,9,0,4,8,16,3,7,11,2] [17] [] t211060 = true := by
  decide +kernel
def t210695 : CertTree := (.conflictDup 1 3 7 10)
theorem t210695_ok : checkTreeNode 12 85 17 [1,5,16,8,4,15,10,3,11,7,2] [] [] t210695 = true := by
  decide +kernel
def t210694 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210694_ok : checkTreeNode 12 85 17 [1,5,0,8,4,15,10,3,11,7,2] [16] [] t210694 = true := by
  decide +kernel
def t210693 : CertTree := (.branch false t211060 [(3,t211061)])
theorem t210693_ok : checkTreeNode 12 85 17 [1,5,9,0,4,8,16,3,7,11,2] [] [] t210693 = true := by
  dsimp only [t210693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211060_ok,t211061_ok]
  decide +kernel
def t210692 : CertTree := (.conflictDup 3 5 8 11)
theorem t210692_ok : checkTreeNode 12 85 17 [1,5,9,16,4,8,0,3,7,11,2] [] [] t210692 = true := by
  decide +kernel
def t210691 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210691_ok : checkTreeNode 12 85 17 [1,5,9,0,4,8,0,3,7,11,2] [16] [] t210691 = true := by
  decide +kernel
def t209642 : CertTree := (.conflictDup 4 6 8 11)
theorem t209642_ok : checkTreeNode 12 85 16 [1,5,0,8,4,15,11,3,10,7,2] [] [] t209642 = true := by
  decide +kernel
def t209641 : CertTree := (.conflictDup 1 3 7 10)
theorem t209641_ok : checkTreeNode 12 85 16 [1,5,15,8,4,0,11,3,10,7,2] [] [] t209641 = true := by
  decide +kernel
def t209640 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209640_ok : checkTreeNode 12 85 16 [1,5,0,8,4,0,11,3,10,7,2] [15] [] t209640 = true := by
  decide +kernel
def t209639 : CertTree := (.branch false t210694 [(2,t210695)])
theorem t209639_ok : checkTreeNode 12 85 16 [1,5,0,8,4,15,10,3,11,7,2] [] [] t209639 = true := by
  dsimp only [t209639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210694_ok,t210695_ok]
  decide +kernel
def t209638 : CertTree := (.conflictDup 1 3 8 11)
theorem t209638_ok : checkTreeNode 12 85 16 [1,5,15,8,4,0,10,3,11,7,2] [] [] t209638 = true := by
  decide +kernel
def t209637 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209637_ok : checkTreeNode 12 85 16 [1,5,0,8,4,0,10,3,11,7,2] [15] [] t209637 = true := by
  decide +kernel
def t209636 : CertTree := (.branch false t210691 [(3,t210692),(6,t210693)])
theorem t209636_ok : checkTreeNode 12 85 16 [1,5,9,0,4,8,0,3,7,11,2] [] [] t209636 = true := by
  dsimp only [t209636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210691_ok,t210692_ok,t210693_ok]
  decide +kernel
def t209635 : CertTree := (.conflictDup 4 8 8 11)
theorem t209635_ok : checkTreeNode 12 85 16 [1,5,8,0,4,12,7,3,15,9,2] [] [] t209635 = true := by
  decide +kernel
def t209634 : CertTree := (.conflictDup 3 5 5 7)
theorem t209634_ok : checkTreeNode 12 85 16 [1,5,8,15,4,12,7,3,0,9,2] [] [] t209634 = true := by
  decide +kernel
def t209633 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209633_ok : checkTreeNode 12 85 16 [1,5,8,0,4,12,7,3,0,9,2] [15] [] t209633 = true := by
  decide +kernel
def t206045 : CertTree := (.conflictDup 6 8 8 10)
theorem t206045_ok : checkTreeNode 12 85 15 [1,5,0,11,4,8,14,3,10,7,2] [] [] t206045 = true := by
  decide +kernel
def t206044 : CertTree := (.conflictDup 1 3 8 11)
theorem t206044_ok : checkTreeNode 12 85 15 [1,5,14,11,4,8,0,3,10,7,2] [] [] t206044 = true := by
  decide +kernel
def t206043 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t206043_ok : checkTreeNode 12 85 15 [1,5,0,11,4,8,0,3,10,7,2] [14] [] t206043 = true := by
  decide +kernel
def t206042 : CertTree := (.conflictDup 3 6 8 11)
theorem t206042_ok : checkTreeNode 12 85 15 [1,5,0,11,4,8,10,3,14,7,2] [] [] t206042 = true := by
  decide +kernel
def t206041 : CertTree := (.conflictDup 2 4 4 8)
theorem t206041_ok : checkTreeNode 12 85 15 [1,5,14,11,4,8,10,3,0,7,2] [] [] t206041 = true := by
  decide +kernel
def t206040 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206040_ok : checkTreeNode 12 85 15 [1,5,0,11,4,8,10,3,0,7,2] [14] [] t206040 = true := by
  decide +kernel
def t206039 : CertTree := (.conflictDup 5 8 8 10)
theorem t206039_ok : checkTreeNode 12 85 15 [1,5,11,0,4,8,10,3,14,7,2] [] [] t206039 = true := by
  decide +kernel
def t206038 : CertTree := (.conflictDup 3 5 5 7)
theorem t206038_ok : checkTreeNode 12 85 15 [1,5,11,14,4,8,10,3,0,7,2] [] [] t206038 = true := by
  decide +kernel
def t206037 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206037_ok : checkTreeNode 12 85 15 [1,5,11,0,4,8,10,3,0,7,2] [14] [] t206037 = true := by
  decide +kernel
def t206036 : CertTree := (.branch false t209640 [(2,t209641),(5,t209642)])
theorem t206036_ok : checkTreeNode 12 85 15 [1,5,0,8,4,0,11,3,10,7,2] [] [] t206036 = true := by
  dsimp only [t206036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209640_ok,t209641_ok,t209642_ok]
  decide +kernel
def t206035 : CertTree := (.conflictDup 6 8 8 10)
theorem t206035_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,14,3,10,7,2] [] [] t206035 = true := by
  decide +kernel
def t206034 : CertTree := (.conflictDup 1 3 8 11)
theorem t206034_ok : checkTreeNode 12 85 15 [1,5,14,8,4,11,0,3,10,7,2] [] [] t206034 = true := by
  decide +kernel
def t206033 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t206033_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,0,3,10,7,2] [14] [] t206033 = true := by
  decide +kernel
def t206032 : CertTree := (.branch false t209637 [(2,t209638),(5,t209639)])
theorem t206032_ok : checkTreeNode 12 85 15 [1,5,0,8,4,0,10,3,11,7,2] [] [] t206032 = true := by
  dsimp only [t206032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209637_ok,t209638_ok,t209639_ok]
  decide +kernel
def t206031 : CertTree := (.conflictDup 3 6 8 11)
theorem t206031_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,10,3,14,7,2] [] [] t206031 = true := by
  decide +kernel
def t206030 : CertTree := (.conflictDup 0 4 4 8)
theorem t206030_ok : checkTreeNode 12 85 15 [1,5,14,8,4,11,10,3,0,7,2] [] [] t206030 = true := by
  decide +kernel
def t206029 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206029_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,10,3,0,7,2] [14] [] t206029 = true := by
  decide +kernel
def t206028 : CertTree := (.conflictDup 3 5 6 8)
theorem t206028_ok : checkTreeNode 12 85 15 [1,5,0,13,4,8,14,3,7,9,2] [] [] t206028 = true := by
  decide +kernel
def t206027 : CertTree := (.conflictDup 1 3 7 10)
theorem t206027_ok : checkTreeNode 12 85 15 [1,5,14,13,4,8,0,3,7,9,2] [] [] t206027 = true := by
  decide +kernel
def t206026 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t206026_ok : checkTreeNode 12 85 15 [1,5,0,13,4,8,0,3,7,9,2] [14] [] t206026 = true := by
  decide +kernel
def t206025 : CertTree := (.advance 0 3 t209636)
theorem t206025_ok : checkTreeNode 12 85 15 [1,5,9,0,4,8,0,3,7,11,2] [] [] t206025 = true := by
  dsimp only [t206025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209636_ok]
  decide +kernel
def t206024 : CertTree := (.conflictDup 4 6 6 8)
theorem t206024_ok : checkTreeNode 12 85 15 [1,5,0,8,4,13,14,3,7,9,2] [] [] t206024 = true := by
  decide +kernel
def t206023 : CertTree := (.conflictDup 1 3 7 10)
theorem t206023_ok : checkTreeNode 12 85 15 [1,5,14,8,4,13,0,3,7,9,2] [] [] t206023 = true := by
  decide +kernel
def t206022 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t206022_ok : checkTreeNode 12 85 15 [1,5,0,8,4,13,0,3,7,9,2] [14] [] t206022 = true := by
  decide +kernel
def t206021 : CertTree := (.branch false t209633 [(3,t209634),(8,t209635)])
theorem t206021_ok : checkTreeNode 12 85 15 [1,5,8,0,4,12,7,3,0,9,2] [] [] t206021 = true := by
  dsimp only [t206021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209633_ok,t209634_ok,t209635_ok]
  decide +kernel
def t206020 : CertTree := (.conflictDup 3 6 8 11)
theorem t206020_ok : checkTreeNode 12 85 15 [1,5,0,13,4,7,9,3,14,8,2] [] [] t206020 = true := by
  decide +kernel
def t206019 : CertTree := (.conflictDup 1 3 5 8)
theorem t206019_ok : checkTreeNode 12 85 15 [1,5,14,13,4,7,9,3,0,8,2] [] [] t206019 = true := by
  decide +kernel
def t206018 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206018_ok : checkTreeNode 12 85 15 [1,5,0,13,4,7,9,3,0,8,2] [14] [] t206018 = true := by
  decide +kernel
def t206017 : CertTree := (.conflictDup 5 8 8 10)
theorem t206017_ok : checkTreeNode 12 85 15 [1,5,0,9,4,7,12,3,14,8,2] [] [] t206017 = true := by
  decide +kernel
def t206016 : CertTree := (.conflictDup 1 3 5 7)
theorem t206016_ok : checkTreeNode 12 85 15 [1,5,14,9,4,7,12,3,0,8,2] [] [] t206016 = true := by
  decide +kernel
def t206015 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206015_ok : checkTreeNode 12 85 15 [1,5,0,9,4,7,12,3,0,8,2] [14] [] t206015 = true := by
  decide +kernel
def t206014 : CertTree := (.conflictDup 3 6 6 9)
theorem t206014_ok : checkTreeNode 12 85 15 [1,5,0,7,4,14,13,3,9,8,2] [] [] t206014 = true := by
  decide +kernel
def t206013 : CertTree := (.conflictDup 1 3 8 11)
theorem t206013_ok : checkTreeNode 12 85 15 [1,5,14,7,4,0,13,3,9,8,2] [] [] t206013 = true := by
  decide +kernel
def t206012 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206012_ok : checkTreeNode 12 85 15 [1,5,0,7,4,0,13,3,9,8,2] [14] [] t206012 = true := by
  decide +kernel
def t196371 : CertTree := (.conflictDup 4 7 8 11)
theorem t196371_ok : checkTreeNode 12 85 14 [1,5,0,12,4,10,8,3,13,7,2] [] [] t196371 = true := by
  decide +kernel
def t196370 : CertTree := (.conflictDup 1 3 5 7)
theorem t196370_ok : checkTreeNode 12 85 14 [1,5,13,12,4,10,8,3,0,7,2] [] [] t196370 = true := by
  decide +kernel
def t196369 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196369_ok : checkTreeNode 12 85 14 [1,5,0,12,4,10,8,3,0,7,2] [13] [] t196369 = true := by
  decide +kernel
def t196368 : CertTree := (.conflictDup 5 7 8 11)
theorem t196368_ok : checkTreeNode 12 85 14 [1,5,0,10,4,13,8,3,12,7,2] [] [] t196368 = true := by
  decide +kernel
def t196367 : CertTree := (.conflictDup 0 3 8 10)
theorem t196367_ok : checkTreeNode 12 85 14 [1,5,13,10,4,0,8,3,12,7,2] [] [] t196367 = true := by
  decide +kernel
def t196366 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196366_ok : checkTreeNode 12 85 14 [1,5,0,10,4,0,8,3,12,7,2] [13] [] t196366 = true := by
  decide +kernel
def t196365 : CertTree := (.conflictDup 5 7 8 10)
theorem t196365_ok : checkTreeNode 12 85 14 [1,5,0,10,4,12,8,3,13,7,2] [] [] t196365 = true := by
  decide +kernel
def t196364 : CertTree := (.conflictDup 2 4 5 8)
theorem t196364_ok : checkTreeNode 12 85 14 [1,5,13,10,4,12,8,3,0,7,2] [] [] t196364 = true := by
  decide +kernel
def t196363 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196363_ok : checkTreeNode 12 85 14 [1,5,0,10,4,12,8,3,0,7,2] [13] [] t196363 = true := by
  decide +kernel
def t196362 : CertTree := (.conflictDup 2 4 8 11)
theorem t196362_ok : checkTreeNode 12 85 14 [1,5,12,10,4,0,8,3,13,7,2] [] [] t196362 = true := by
  decide +kernel
def t196361 : CertTree := (.conflictDup 0 4 4 8)
theorem t196361_ok : checkTreeNode 12 85 14 [1,5,12,10,4,13,8,3,0,7,2] [] [] t196361 = true := by
  decide +kernel
def t196360 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196360_ok : checkTreeNode 12 85 14 [1,5,12,10,4,0,8,3,0,7,2] [13] [] t196360 = true := by
  decide +kernel
def t196359 : CertTree := (.branch false t206043 [(2,t206044),(6,t206045)])
theorem t196359_ok : checkTreeNode 12 85 14 [1,5,0,11,4,8,0,3,10,7,2] [] [] t196359 = true := by
  dsimp only [t196359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206043_ok,t206044_ok,t206045_ok]
  decide +kernel
def t196358 : CertTree := (.branch false t206040 [(2,t206041),(8,t206042)])
theorem t196358_ok : checkTreeNode 12 85 14 [1,5,0,11,4,8,10,3,0,7,2] [] [] t196358 = true := by
  dsimp only [t196358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206040_ok,t206041_ok,t206042_ok]
  decide +kernel
def t196357 : CertTree := (.branch false t206037 [(3,t206038),(8,t206039)])
theorem t196357_ok : checkTreeNode 12 85 14 [1,5,11,0,4,8,10,3,0,7,2] [] [] t196357 = true := by
  dsimp only [t196357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206037_ok,t206038_ok,t206039_ok]
  decide +kernel
def t196356 : CertTree := (.conflictDup 5 7 7 10)
theorem t196356_ok : checkTreeNode 12 85 14 [1,5,10,0,4,8,13,3,11,7,2] [] [] t196356 = true := by
  decide +kernel
def t196355 : CertTree := (.conflictDup 2 4 7 11)
theorem t196355_ok : checkTreeNode 12 85 14 [1,5,10,13,4,8,0,3,11,7,2] [] [] t196355 = true := by
  decide +kernel
def t196354 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t196354_ok : checkTreeNode 12 85 14 [1,5,10,0,4,8,0,3,11,7,2] [13] [] t196354 = true := by
  decide +kernel
def t196353 : CertTree := (.conflictDup 5 8 8 11)
theorem t196353_ok : checkTreeNode 12 85 14 [1,5,10,0,4,8,11,3,13,7,2] [] [] t196353 = true := by
  decide +kernel
def t196352 : CertTree := (.conflictDup 2 4 4 7)
theorem t196352_ok : checkTreeNode 12 85 14 [1,5,10,13,4,8,11,3,0,7,2] [] [] t196352 = true := by
  decide +kernel
def t196351 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196351_ok : checkTreeNode 12 85 14 [1,5,10,0,4,8,11,3,0,7,2] [13] [] t196351 = true := by
  decide +kernel
def t196350 : CertTree := (.advance 6 8 t206036)
theorem t196350_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,11,3,10,7,2] [] [] t196350 = true := by
  dsimp only [t196350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206036_ok]
  decide +kernel
def t196349 : CertTree := (.branch false t206033 [(2,t206034),(6,t206035)])
theorem t196349_ok : checkTreeNode 12 85 14 [1,5,0,8,4,11,0,3,10,7,2] [] [] t196349 = true := by
  dsimp only [t196349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206033_ok,t206034_ok,t206035_ok]
  decide +kernel
def t196348 : CertTree := (.advance 7 9 t206032)
theorem t196348_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,10,3,11,7,2] [] [] t196348 = true := by
  dsimp only [t196348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206032_ok]
  decide +kernel
def t196347 : CertTree := (.branch false t206029 [(2,t206030),(8,t206031)])
theorem t196347_ok : checkTreeNode 12 85 14 [1,5,0,8,4,11,10,3,0,7,2] [] [] t196347 = true := by
  dsimp only [t196347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206029_ok,t206030_ok,t206031_ok]
  decide +kernel
def t196346 : CertTree := (.conflictDup 6 8 8 10)
theorem t196346_ok : checkTreeNode 12 85 14 [1,5,0,0,4,8,13,3,7,9,2] [] [] t196346 = true := by
  decide +kernel
def t196345 : CertTree := (.branch false t206026 [(2,t206027),(6,t206028)])
theorem t196345_ok : checkTreeNode 12 85 14 [1,5,0,13,4,8,0,3,7,9,2] [] [] t196345 = true := by
  dsimp only [t196345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206026_ok,t206027_ok,t206028_ok]
  decide +kernel
def t196344 : CertTree := (.conflictDup 1 3 8 11)
theorem t196344_ok : checkTreeNode 12 85 14 [1,5,13,0,4,8,0,3,7,9,2] [] [] t196344 = true := by
  decide +kernel
def t196343 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t196343_ok : checkTreeNode 12 85 14 [1,5,0,0,4,8,0,3,7,9,2] [13] [] t196343 = true := by
  decide +kernel
def t196342 : CertTree := (.advance 1 3 t206025)
theorem t196342_ok : checkTreeNode 12 85 14 [1,5,9,0,4,8,0,3,7,11,2] [] [] t196342 = true := by
  dsimp only [t196342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206025_ok]
  decide +kernel
def t196341 : CertTree := (.conflictDup 6 8 8 10)
theorem t196341_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,13,3,7,9,2] [] [] t196341 = true := by
  decide +kernel
def t196340 : CertTree := (.branch false t206022 [(2,t206023),(6,t206024)])
theorem t196340_ok : checkTreeNode 12 85 14 [1,5,0,8,4,13,0,3,7,9,2] [] [] t196340 = true := by
  dsimp only [t196340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206022_ok,t206023_ok,t206024_ok]
  decide +kernel
def t196339 : CertTree := (.conflictDup 1 3 8 11)
theorem t196339_ok : checkTreeNode 12 85 14 [1,5,13,8,4,0,0,3,7,9,2] [] [] t196339 = true := by
  decide +kernel
def t196338 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t196338_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,0,3,7,9,2] [13] [] t196338 = true := by
  decide +kernel
def t196337 : CertTree := (.advance 0 3 t206021)
theorem t196337_ok : checkTreeNode 12 85 14 [1,5,8,0,4,12,7,3,0,9,2] [] [] t196337 = true := by
  dsimp only [t196337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206021_ok]
  decide +kernel
def t196336 : CertTree := (.conflictDup 5 7 7 10)
theorem t196336_ok : checkTreeNode 12 85 14 [1,5,0,0,4,7,13,3,9,8,2] [] [] t196336 = true := by
  decide +kernel
def t196335 : CertTree := (.conflictDup 3 5 8 10)
theorem t196335_ok : checkTreeNode 12 85 14 [1,5,0,13,4,7,0,3,9,8,2] [] [] t196335 = true := by
  decide +kernel
def t196334 : CertTree := (.conflictDup 0 3 8 11)
theorem t196334_ok : checkTreeNode 12 85 14 [1,5,13,0,4,7,0,3,9,8,2] [] [] t196334 = true := by
  decide +kernel
def t196333 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t196333_ok : checkTreeNode 12 85 14 [1,5,0,0,4,7,0,3,9,8,2] [13] [] t196333 = true := by
  decide +kernel
def t196332 : CertTree := (.conflictDup 4 8 8 11)
theorem t196332_ok : checkTreeNode 12 85 14 [1,5,0,0,4,7,9,3,13,8,2] [] [] t196332 = true := by
  decide +kernel
def t196331 : CertTree := (.branch false t206018 [(2,t206019),(8,t206020)])
theorem t196331_ok : checkTreeNode 12 85 14 [1,5,0,13,4,7,9,3,0,8,2] [] [] t196331 = true := by
  dsimp only [t196331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206018_ok,t206019_ok,t206020_ok]
  decide +kernel
def t196330 : CertTree := (.conflictDup 0 3 5 8)
theorem t196330_ok : checkTreeNode 12 85 14 [1,5,13,0,4,7,9,3,0,8,2] [] [] t196330 = true := by
  decide +kernel
def t196329 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t196329_ok : checkTreeNode 12 85 14 [1,5,0,0,4,7,9,3,0,8,2] [13] [] t196329 = true := by
  decide +kernel
def t196328 : CertTree := (.branch false t206015 [(2,t206016),(8,t206017)])
theorem t196328_ok : checkTreeNode 12 85 14 [1,5,0,9,4,7,12,3,0,8,2] [] [] t196328 = true := by
  dsimp only [t196328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206015_ok,t206016_ok,t206017_ok]
  decide +kernel
def t196327 : CertTree := (.branch false t206012 [(2,t206013),(5,t206014)])
theorem t196327_ok : checkTreeNode 12 85 14 [1,5,0,7,4,0,13,3,9,8,2] [] [] t196327 = true := by
  dsimp only [t196327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206012_ok,t206013_ok,t206014_ok]
  decide +kernel
def t196326 : CertTree := (.conflictDup 4 6 8 10)
theorem t196326_ok : checkTreeNode 12 85 14 [1,5,0,7,4,13,0,3,9,8,2] [] [] t196326 = true := by
  decide +kernel
def t196325 : CertTree := (.conflictDup 0 3 8 11)
theorem t196325_ok : checkTreeNode 12 85 14 [1,5,13,7,4,0,0,3,9,8,2] [] [] t196325 = true := by
  decide +kernel
def t196324 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t196324_ok : checkTreeNode 12 85 14 [1,5,0,7,4,0,0,3,9,8,2] [13] [] t196324 = true := by
  decide +kernel
def t176167 : CertTree := (.conflictDup 5 8 8 11)
theorem t176167_ok : checkTreeNode 12 85 13 [1,5,0,0,4,10,8,3,12,7,2] [] [] t176167 = true := by
  decide +kernel
def t176166 : CertTree := (.branch false t196369 [(2,t196370),(8,t196371)])
theorem t176166_ok : checkTreeNode 12 85 13 [1,5,0,12,4,10,8,3,0,7,2] [] [] t176166 = true := by
  dsimp only [t176166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196369_ok,t196370_ok,t196371_ok]
  decide +kernel
def t176165 : CertTree := (.conflictDup 0 3 5 7)
theorem t176165_ok : checkTreeNode 12 85 13 [1,5,12,0,4,10,8,3,0,7,2] [] [] t176165 = true := by
  decide +kernel
def t176164 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176164_ok : checkTreeNode 12 85 13 [1,5,0,0,4,10,8,3,0,7,2] [12] [] t176164 = true := by
  decide +kernel
def t176163 : CertTree := (.branch false t196366 [(2,t196367),(5,t196368)])
theorem t176163_ok : checkTreeNode 12 85 13 [1,5,0,10,4,0,8,3,12,7,2] [] [] t176163 = true := by
  dsimp only [t176163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196366_ok,t196367_ok,t196368_ok]
  decide +kernel
def t176162 : CertTree := (.branch false t196363 [(2,t196364),(8,t196365)])
theorem t176162_ok : checkTreeNode 12 85 13 [1,5,0,10,4,12,8,3,0,7,2] [] [] t176162 = true := by
  dsimp only [t176162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196363_ok,t196364_ok,t196365_ok]
  decide +kernel
def t176161 : CertTree := (.branch false t196360 [(5,t196361),(8,t196362)])
theorem t176161_ok : checkTreeNode 12 85 13 [1,5,12,10,4,0,8,3,0,7,2] [] [] t176161 = true := by
  dsimp only [t176161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196360_ok,t196361_ok,t196362_ok]
  decide +kernel
def t176160 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176160_ok : checkTreeNode 12 85 13 [1,5,0,10,4,0,8,3,0,7,2] [12] [] t176160 = true := by
  decide +kernel
def t176159 : CertTree := (.conflictDup 1 3 7 9)
theorem t176159_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,8,3,12,7,2] [] [] t176159 = true := by
  decide +kernel
def t176158 : CertTree := (.conflictDup 0 3 4 6)
theorem t176158_ok : checkTreeNode 12 85 13 [1,5,10,0,4,12,8,3,0,7,2] [] [] t176158 = true := by
  decide +kernel
def t176157 : CertTree := (.conflictDup 0 3 3 5)
theorem t176157_ok : checkTreeNode 12 85 13 [1,5,10,12,4,0,8,3,0,7,2] [] [] t176157 = true := by
  decide +kernel
def t176156 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176156_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,8,3,0,7,2] [12] [] t176156 = true := by
  decide +kernel
def t176155 : CertTree := (.advance 7 9 t196359)
theorem t176155_ok : checkTreeNode 12 85 13 [1,5,0,11,4,8,0,3,10,7,2] [] [] t176155 = true := by
  dsimp only [t176155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196359_ok]
  decide +kernel
def t176154 : CertTree := (.advance 6 8 t196358)
theorem t176154_ok : checkTreeNode 12 85 13 [1,5,0,11,4,8,10,3,0,7,2] [] [] t176154 = true := by
  dsimp only [t176154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196358_ok]
  decide +kernel
def t176153 : CertTree := (.advance 6 8 t196357)
theorem t176153_ok : checkTreeNode 12 85 13 [1,5,11,0,4,8,10,3,0,7,2] [] [] t176153 = true := by
  dsimp only [t176153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196357_ok]
  decide +kernel
def t176152 : CertTree := (.branch false t196354 [(3,t196355),(6,t196356)])
theorem t176152_ok : checkTreeNode 12 85 13 [1,5,10,0,4,8,0,3,11,7,2] [] [] t176152 = true := by
  dsimp only [t176152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196354_ok,t196355_ok,t196356_ok]
  decide +kernel
def t176151 : CertTree := (.branch false t196351 [(3,t196352),(8,t196353)])
theorem t176151_ok : checkTreeNode 12 85 13 [1,5,10,0,4,8,11,3,0,7,2] [] [] t176151 = true := by
  dsimp only [t176151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196351_ok,t196352_ok,t196353_ok]
  decide +kernel
def t176150 : CertTree := (.advance 7 9 t196350)
theorem t176150_ok : checkTreeNode 12 85 13 [1,5,0,8,4,0,11,3,10,7,2] [] [] t176150 = true := by
  dsimp only [t176150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196350_ok]
  decide +kernel
def t176149 : CertTree := (.advance 7 9 t196349)
theorem t176149_ok : checkTreeNode 12 85 13 [1,5,0,8,4,11,0,3,10,7,2] [] [] t176149 = true := by
  dsimp only [t176149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196349_ok]
  decide +kernel
def t176148 : CertTree := (.advance 6 8 t196348)
theorem t176148_ok : checkTreeNode 12 85 13 [1,5,0,8,4,0,10,3,11,7,2] [] [] t176148 = true := by
  dsimp only [t176148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196348_ok]
  decide +kernel
def t176147 : CertTree := (.advance 6 8 t196347)
theorem t176147_ok : checkTreeNode 12 85 13 [1,5,0,8,4,11,10,3,0,7,2] [] [] t176147 = true := by
  dsimp only [t176147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196347_ok]
  decide +kernel
def t176146 : CertTree := (.branch false t196343 [(2,t196344),(3,t196345),(6,t196346)])
theorem t176146_ok : checkTreeNode 12 85 13 [1,5,0,0,4,8,0,3,7,9,2] [] [] t176146 = true := by
  dsimp only [t176146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196343_ok,t196344_ok,t196345_ok,t196346_ok]
  decide +kernel
def t176145 : CertTree := (.advance 9 11 t196342)
theorem t176145_ok : checkTreeNode 12 85 13 [1,5,9,0,4,8,0,3,7,11,2] [] [] t176145 = true := by
  dsimp only [t176145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196342_ok]
  decide +kernel
def t176144 : CertTree := (.branch false t196338 [(2,t196339),(5,t196340),(6,t196341)])
theorem t176144_ok : checkTreeNode 12 85 13 [1,5,0,8,4,0,0,3,7,9,2] [] [] t176144 = true := by
  dsimp only [t176144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196338_ok,t196339_ok,t196340_ok,t196341_ok]
  decide +kernel
def t176143 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t176143_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,7,3,12,9,2] [] [] t176143 = true := by
  decide +kernel
def t176142 : CertTree := (.advance 1 3 t196337)
theorem t176142_ok : checkTreeNode 12 85 13 [1,5,8,0,4,12,7,3,0,9,2] [] [] t176142 = true := by
  dsimp only [t176142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196337_ok]
  decide +kernel
def t176141 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t176141_ok : checkTreeNode 12 85 13 [1,5,8,12,4,0,7,3,0,9,2] [] [] t176141 = true := by
  decide +kernel
def t176140 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176140_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,7,3,0,9,2] [12] [] t176140 = true := by
  decide +kernel
def t176139 : CertTree := (.branch false t196333 [(2,t196334),(3,t196335),(6,t196336)])
theorem t176139_ok : checkTreeNode 12 85 13 [1,5,0,0,4,7,0,3,9,8,2] [] [] t176139 = true := by
  dsimp only [t176139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196333_ok,t196334_ok,t196335_ok,t196336_ok]
  decide +kernel
def t176138 : CertTree := (.branch false t196329 [(2,t196330),(3,t196331),(8,t196332)])
theorem t176138_ok : checkTreeNode 12 85 13 [1,5,0,0,4,7,9,3,0,8,2] [] [] t176138 = true := by
  dsimp only [t176138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196329_ok,t196330_ok,t196331_ok,t196332_ok]
  decide +kernel
def t176137 : CertTree := (.conflictDup 3 6 8 10)
theorem t176137_ok : checkTreeNode 12 85 13 [1,5,0,9,4,7,0,3,12,8,2] [] [] t176137 = true := by
  decide +kernel
def t176136 : CertTree := (.advance 3 5 t196328)
theorem t176136_ok : checkTreeNode 12 85 13 [1,5,0,9,4,7,12,3,0,8,2] [] [] t176136 = true := by
  dsimp only [t176136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196328_ok]
  decide +kernel
def t176135 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t176135_ok : checkTreeNode 12 85 13 [1,5,12,9,4,7,0,3,0,8,2] [] [] t176135 = true := by
  decide +kernel
def t176134 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176134_ok : checkTreeNode 12 85 13 [1,5,0,9,4,7,0,3,0,8,2] [12] [] t176134 = true := by
  decide +kernel
def t176133 : CertTree := (.conflictDup 0 3 7 9)
theorem t176133_ok : checkTreeNode 12 85 13 [1,5,9,0,4,7,0,3,12,8,2] [] [] t176133 = true := by
  decide +kernel
def t176132 : CertTree := (.conflictDup 0 3 6 8)
theorem t176132_ok : checkTreeNode 12 85 13 [1,5,9,0,4,7,12,3,0,8,2] [] [] t176132 = true := by
  decide +kernel
def t176131 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t176131_ok : checkTreeNode 12 85 13 [1,5,9,12,4,7,0,3,0,8,2] [] [] t176131 = true := by
  decide +kernel
def t176130 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176130_ok : checkTreeNode 12 85 13 [1,5,9,0,4,7,0,3,0,8,2] [12] [] t176130 = true := by
  decide +kernel
def t176129 : CertTree := (.branch false t196324 [(2,t196325),(5,t196326),(6,t196327)])
theorem t176129_ok : checkTreeNode 12 85 13 [1,5,0,7,4,0,0,3,9,8,2] [] [] t176129 = true := by
  dsimp only [t176129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196324_ok,t196325_ok,t196326_ok,t196327_ok]
  decide +kernel
def t176128 : CertTree := (.conflictDup 3 6 8 10)
theorem t176128_ok : checkTreeNode 12 85 13 [1,5,0,7,4,9,0,3,12,8,2] [] [] t176128 = true := by
  decide +kernel
def t176127 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t176127_ok : checkTreeNode 12 85 13 [1,5,0,7,4,9,12,3,0,8,2] [] [] t176127 = true := by
  decide +kernel
def t176126 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t176126_ok : checkTreeNode 12 85 13 [1,5,12,7,4,9,0,3,0,8,2] [] [] t176126 = true := by
  decide +kernel
def t176125 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176125_ok : checkTreeNode 12 85 13 [1,5,0,7,4,9,0,3,0,8,2] [12] [] t176125 = true := by
  decide +kernel
def t142698 : CertTree := (.branch false t176164 [(2,t176165),(3,t176166),(8,t176167)])
theorem t142698_ok : checkTreeNode 12 85 12 [1,5,0,0,4,10,8,3,0,7,2] [] [] t142698 = true := by
  dsimp only [t142698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176164_ok,t176165_ok,t176166_ok,t176167_ok]
  decide +kernel
def t142697 : CertTree := (.branch false t176160 [(2,t176161),(5,t176162),(8,t176163)])
theorem t142697_ok : checkTreeNode 12 85 12 [1,5,0,10,4,0,8,3,0,7,2] [] [] t142697 = true := by
  dsimp only [t142697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176160_ok,t176161_ok,t176162_ok,t176163_ok]
  decide +kernel
def t142696 : CertTree := (.branch false t176156 [(3,t176157),(5,t176158),(8,t176159)])
theorem t142696_ok : checkTreeNode 12 85 12 [1,5,10,0,4,0,8,3,0,7,2] [] [] t142696 = true := by
  dsimp only [t142696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176156_ok,t176157_ok,t176158_ok,t176159_ok]
  decide +kernel
def t142695 : CertTree := (.conflictDup 5 7 8 11)
theorem t142695_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,11,3,10,7,2] [] [] t142695 = true := by
  decide +kernel
def t142694 : CertTree := (.advance 4 6 t176155)
theorem t142694_ok : checkTreeNode 12 85 12 [1,5,0,11,4,8,0,3,10,7,2] [] [] t142694 = true := by
  dsimp only [t142694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176155_ok]
  decide +kernel
def t142693 : CertTree := (.conflictDup 0 3 8 10)
theorem t142693_ok : checkTreeNode 12 85 12 [1,5,11,0,4,8,0,3,10,7,2] [] [] t142693 = true := by
  decide +kernel
def t142692 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142692_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,0,3,10,7,2] [11] [] t142692 = true := by
  decide +kernel
def t142691 : CertTree := (.conflictDup 5 7 8 10)
theorem t142691_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,10,3,11,7,2] [] [] t142691 = true := by
  decide +kernel
def t142690 : CertTree := (.advance 4 6 t176154)
theorem t142690_ok : checkTreeNode 12 85 12 [1,5,0,11,4,8,10,3,0,7,2] [] [] t142690 = true := by
  dsimp only [t142690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176154_ok]
  decide +kernel
def t142689 : CertTree := (.advance 4 6 t176153)
theorem t142689_ok : checkTreeNode 12 85 12 [1,5,11,0,4,8,10,3,0,7,2] [] [] t142689 = true := by
  dsimp only [t142689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176153_ok]
  decide +kernel
def t142688 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142688_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,10,3,0,7,2] [11] [] t142688 = true := by
  decide +kernel
def t142687 : CertTree := (.conflictDup 3 5 7 9)
theorem t142687_ok : checkTreeNode 12 85 12 [1,5,0,10,4,8,0,3,11,7,2] [] [] t142687 = true := by
  decide +kernel
def t142686 : CertTree := (.conflictDup 3 5 6 8)
theorem t142686_ok : checkTreeNode 12 85 12 [1,5,0,10,4,8,11,3,0,7,2] [] [] t142686 = true := by
  decide +kernel
def t142685 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t142685_ok : checkTreeNode 12 85 12 [1,5,11,10,4,8,0,3,0,7,2] [] [] t142685 = true := by
  decide +kernel
def t142684 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142684_ok : checkTreeNode 12 85 12 [1,5,0,10,4,8,0,3,0,7,2] [11] [] t142684 = true := by
  decide +kernel
def t142683 : CertTree := (.advance 4 6 t176152)
theorem t142683_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,0,3,11,7,2] [] [] t142683 = true := by
  dsimp only [t142683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176152_ok]
  decide +kernel
def t142682 : CertTree := (.advance 4 6 t176151)
theorem t142682_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,11,3,0,7,2] [] [] t142682 = true := by
  dsimp only [t142682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176151_ok]
  decide +kernel
def t142681 : CertTree := (.conflictDup 1 3 3 5)
theorem t142681_ok : checkTreeNode 12 85 12 [1,5,10,11,4,8,0,3,0,7,2] [] [] t142681 = true := by
  decide +kernel
def t142680 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142680_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,0,3,0,7,2] [11] [] t142680 = true := by
  decide +kernel
def t142679 : CertTree := (.advance 3 5 t176150)
theorem t142679_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,11,3,10,7,2] [] [] t142679 = true := by
  dsimp only [t142679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176150_ok]
  decide +kernel
def t142678 : CertTree := (.advance 3 5 t176149)
theorem t142678_ok : checkTreeNode 12 85 12 [1,5,0,8,4,11,0,3,10,7,2] [] [] t142678 = true := by
  dsimp only [t142678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176149_ok]
  decide +kernel
def t142677 : CertTree := (.conflictDup 2 4 8 11)
theorem t142677_ok : checkTreeNode 12 85 12 [1,5,11,8,4,0,0,3,10,7,2] [] [] t142677 = true := by
  decide +kernel
def t142676 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142676_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,0,3,10,7,2] [11] [] t142676 = true := by
  decide +kernel
def t142675 : CertTree := (.advance 3 5 t176148)
theorem t142675_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,10,3,11,7,2] [] [] t142675 = true := by
  dsimp only [t142675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176148_ok]
  decide +kernel
def t142674 : CertTree := (.advance 3 5 t176147)
theorem t142674_ok : checkTreeNode 12 85 12 [1,5,0,8,4,11,10,3,0,7,2] [] [] t142674 = true := by
  dsimp only [t142674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176147_ok]
  decide +kernel
def t142673 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t142673_ok : checkTreeNode 12 85 12 [1,5,11,8,4,0,10,3,0,7,2] [] [] t142673 = true := by
  decide +kernel
def t142672 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142672_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,10,3,0,7,2] [11] [] t142672 = true := by
  decide +kernel
def t142671 : CertTree := (.conflictDup 4 6 7 9)
theorem t142671_ok : checkTreeNode 12 85 12 [1,5,0,8,4,10,0,3,11,7,2] [] [] t142671 = true := by
  decide +kernel
def t142670 : CertTree := (.conflictDup 4 6 6 8)
theorem t142670_ok : checkTreeNode 12 85 12 [1,5,0,8,4,10,11,3,0,7,2] [] [] t142670 = true := by
  decide +kernel
def t142669 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142669_ok : checkTreeNode 12 85 12 [1,5,11,8,4,10,0,3,0,7,2] [] [] t142669 = true := by
  decide +kernel
def t142668 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142668_ok : checkTreeNode 12 85 12 [1,5,0,8,4,10,0,3,0,7,2] [11] [] t142668 = true := by
  decide +kernel
def t142667 : CertTree := (.advance 4 6 t176146)
theorem t142667_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,0,3,7,9,2] [] [] t142667 = true := by
  dsimp only [t142667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176146_ok]
  decide +kernel
def t142666 : CertTree := (.conflictDup 3 5 9 11)
theorem t142666_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,0,3,7,11,2] [] [] t142666 = true := by
  decide +kernel
def t142665 : CertTree := (.conflictDup 3 6 6 9)
theorem t142665_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,11,3,7,0,2] [] [] t142665 = true := by
  decide +kernel
def t142664 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t142664_ok : checkTreeNode 12 85 12 [1,5,11,9,4,8,0,3,7,0,2] [] [] t142664 = true := by
  decide +kernel
def t142663 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142663_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,0,3,7,0,2] [11] [] t142663 = true := by
  decide +kernel
def t142662 : CertTree := (.advance 4 6 t176145)
theorem t142662_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,0,3,7,11,2] [] [] t142662 = true := by
  dsimp only [t142662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176145_ok]
  decide +kernel
def t142661 : CertTree := (.conflictDup 1 3 6 8)
theorem t142661_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,11,3,7,0,2] [] [] t142661 = true := by
  decide +kernel
def t142660 : CertTree := (.conflictDup 0 3 3 5)
theorem t142660_ok : checkTreeNode 12 85 12 [1,5,9,11,4,8,0,3,7,0,2] [] [] t142660 = true := by
  decide +kernel
def t142659 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142659_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,0,3,7,0,2] [11] [] t142659 = true := by
  decide +kernel
def t142658 : CertTree := (.advance 3 5 t176144)
theorem t142658_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,0,3,7,9,2] [] [] t142658 = true := by
  dsimp only [t142658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176144_ok]
  decide +kernel
def t142657 : CertTree := (.conflictDup 4 6 9 11)
theorem t142657_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,0,3,7,11,2] [] [] t142657 = true := by
  decide +kernel
def t142656 : CertTree := (.conflictDup 3 6 6 9)
theorem t142656_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,11,3,7,0,2] [] [] t142656 = true := by
  decide +kernel
def t142655 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t142655_ok : checkTreeNode 12 85 12 [1,5,11,8,4,9,0,3,7,0,2] [] [] t142655 = true := by
  decide +kernel
def t142654 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142654_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,0,3,7,0,2] [11] [] t142654 = true := by
  decide +kernel
def t142653 : CertTree := (.branch false t176140 [(3,t176141),(5,t176142),(8,t176143)])
theorem t142653_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,7,3,0,9,2] [] [] t142653 = true := by
  dsimp only [t142653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176140_ok,t176141_ok,t176142_ok,t176143_ok]
  decide +kernel
def t142652 : CertTree := (.advance 7 9 t176139)
theorem t142652_ok : checkTreeNode 12 85 12 [1,5,0,0,4,7,0,3,9,8,2] [] [] t142652 = true := by
  dsimp only [t142652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176139_ok]
  decide +kernel
def t142651 : CertTree := (.advance 6 8 t176138)
theorem t142651_ok : checkTreeNode 12 85 12 [1,5,0,0,4,7,9,3,0,8,2] [] [] t142651 = true := by
  dsimp only [t142651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176138_ok]
  decide +kernel
def t142650 : CertTree := (.branch false t176134 [(2,t176135),(6,t176136),(8,t176137)])
theorem t142650_ok : checkTreeNode 12 85 12 [1,5,0,9,4,7,0,3,0,8,2] [] [] t142650 = true := by
  dsimp only [t142650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176134_ok,t176135_ok,t176136_ok,t176137_ok]
  decide +kernel
def t142649 : CertTree := (.branch false t176130 [(3,t176131),(6,t176132),(8,t176133)])
theorem t142649_ok : checkTreeNode 12 85 12 [1,5,9,0,4,7,0,3,0,8,2] [] [] t142649 = true := by
  dsimp only [t142649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176130_ok,t176131_ok,t176132_ok,t176133_ok]
  decide +kernel
def t142648 : CertTree := (.advance 7 9 t176129)
theorem t142648_ok : checkTreeNode 12 85 12 [1,5,0,7,4,0,0,3,9,8,2] [] [] t142648 = true := by
  dsimp only [t142648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176129_ok]
  decide +kernel
def t142647 : CertTree := (.branch false t176125 [(2,t176126),(6,t176127),(8,t176128)])
theorem t142647_ok : checkTreeNode 12 85 12 [1,5,0,7,4,9,0,3,0,8,2] [] [] t142647 = true := by
  dsimp only [t142647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176125_ok,t176126_ok,t176127_ok,t176128_ok]
  decide +kernel
def t103579 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t103579_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,8,3,10,7,2] [] [] t103579 = true := by
  decide +kernel
def t103578 : CertTree := (.advance 6 8 t142698)
theorem t103578_ok : checkTreeNode 12 85 11 [1,5,0,0,4,10,8,3,0,7,2] [] [] t103578 = true := by
  dsimp only [t103578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142698_ok]
  decide +kernel
def t103577 : CertTree := (.advance 6 8 t142697)
theorem t103577_ok : checkTreeNode 12 85 11 [1,5,0,10,4,0,8,3,0,7,2] [] [] t103577 = true := by
  dsimp only [t103577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142697_ok]
  decide +kernel
def t103576 : CertTree := (.advance 6 8 t142696)
theorem t103576_ok : checkTreeNode 12 85 11 [1,5,10,0,4,0,8,3,0,7,2] [] [] t103576 = true := by
  dsimp only [t103576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142696_ok]
  decide +kernel
def t103575 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103575_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,8,3,0,7,2] [10] [] t103575 = true := by
  decide +kernel
def t103574 : CertTree := (.branch false t142692 [(2,t142693),(3,t142694),(6,t142695)])
theorem t103574_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,0,3,10,7,2] [] [] t103574 = true := by
  dsimp only [t103574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142692_ok,t142693_ok,t142694_ok,t142695_ok]
  decide +kernel
def t103573 : CertTree := (.branch false t142688 [(2,t142689),(3,t142690),(8,t142691)])
theorem t103573_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,10,3,0,7,2] [] [] t103573 = true := by
  dsimp only [t103573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142688_ok,t142689_ok,t142690_ok,t142691_ok]
  decide +kernel
def t103572 : CertTree := (.branch false t142684 [(2,t142685),(6,t142686),(8,t142687)])
theorem t103572_ok : checkTreeNode 12 85 11 [1,5,0,10,4,8,0,3,0,7,2] [] [] t103572 = true := by
  dsimp only [t103572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142684_ok,t142685_ok,t142686_ok,t142687_ok]
  decide +kernel
def t103571 : CertTree := (.branch false t142680 [(3,t142681),(6,t142682),(8,t142683)])
theorem t103571_ok : checkTreeNode 12 85 11 [1,5,10,0,4,8,0,3,0,7,2] [] [] t103571 = true := by
  dsimp only [t103571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142680_ok,t142681_ok,t142682_ok,t142683_ok]
  decide +kernel
def t103570 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103570_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,0,3,0,7,2] [10] [] t103570 = true := by
  decide +kernel
def t103569 : CertTree := (.branch false t142676 [(2,t142677),(5,t142678),(6,t142679)])
theorem t103569_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,0,3,10,7,2] [] [] t103569 = true := by
  dsimp only [t103569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142676_ok,t142677_ok,t142678_ok,t142679_ok]
  decide +kernel
def t103568 : CertTree := (.branch false t142672 [(2,t142673),(5,t142674),(8,t142675)])
theorem t103568_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,10,3,0,7,2] [] [] t103568 = true := by
  dsimp only [t103568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142672_ok,t142673_ok,t142674_ok,t142675_ok]
  decide +kernel
def t103567 : CertTree := (.branch false t142668 [(2,t142669),(6,t142670),(8,t142671)])
theorem t103567_ok : checkTreeNode 12 85 11 [1,5,0,8,4,10,0,3,0,7,2] [] [] t103567 = true := by
  dsimp only [t103567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142668_ok,t142669_ok,t142670_ok,t142671_ok]
  decide +kernel
def t103566 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t103566_ok : checkTreeNode 12 85 11 [1,5,10,8,4,0,0,3,0,7,2] [] [] t103566 = true := by
  decide +kernel
def t103565 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103565_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,0,3,0,7,2] [10] [] t103565 = true := by
  decide +kernel
def t103564 : CertTree := (.conflictDup 1 3 7 9)
theorem t103564_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,0,3,10,7,2] [] [] t103564 = true := by
  decide +kernel
def t103563 : CertTree := (.conflictDup 1 3 6 8)
theorem t103563_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,10,3,0,7,2] [] [] t103563 = true := by
  decide +kernel
def t103562 : CertTree := (.conflictDup 0 3 4 6)
theorem t103562_ok : checkTreeNode 12 85 11 [1,5,8,0,4,10,0,3,0,7,2] [] [] t103562 = true := by
  decide +kernel
def t103561 : CertTree := (.conflictDup 0 3 3 5)
theorem t103561_ok : checkTreeNode 12 85 11 [1,5,8,10,4,0,0,3,0,7,2] [] [] t103561 = true := by
  decide +kernel
def t103560 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103560_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,0,3,0,7,2] [10] [] t103560 = true := by
  decide +kernel
def t103559 : CertTree := (.advance 9 11 t142667)
theorem t103559_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,0,3,7,9,2] [] [] t103559 = true := by
  dsimp only [t103559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142667_ok]
  decide +kernel
def t103558 : CertTree := (.branch false t142663 [(2,t142664),(6,t142665),(9,t142666)])
theorem t103558_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,0,3,7,0,2] [] [] t103558 = true := by
  dsimp only [t103558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142663_ok,t142664_ok,t142665_ok,t142666_ok]
  decide +kernel
def t103557 : CertTree := (.branch false t142659 [(3,t142660),(6,t142661),(9,t142662)])
theorem t103557_ok : checkTreeNode 12 85 11 [1,5,9,0,4,8,0,3,7,0,2] [] [] t103557 = true := by
  dsimp only [t103557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142659_ok,t142660_ok,t142661_ok,t142662_ok]
  decide +kernel
def t103556 : CertTree := (.advance 9 11 t142658)
theorem t103556_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,0,3,7,9,2] [] [] t103556 = true := by
  dsimp only [t103556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142658_ok]
  decide +kernel
def t103555 : CertTree := (.branch false t142654 [(2,t142655),(6,t142656),(9,t142657)])
theorem t103555_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,0,3,7,0,2] [] [] t103555 = true := by
  dsimp only [t103555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142654_ok,t142655_ok,t142656_ok,t142657_ok]
  decide +kernel
def t103554 : CertTree := (.advance 9 11 t142653)
theorem t103554_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,7,3,0,9,2] [] [] t103554 = true := by
  dsimp only [t103554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142653_ok]
  decide +kernel
def t103553 : CertTree := (.advance 4 6 t142652)
theorem t103553_ok : checkTreeNode 12 85 11 [1,5,0,0,4,7,0,3,9,8,2] [] [] t103553 = true := by
  dsimp only [t103553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142652_ok]
  decide +kernel
def t103552 : CertTree := (.advance 4 6 t142651)
theorem t103552_ok : checkTreeNode 12 85 11 [1,5,0,0,4,7,9,3,0,8,2] [] [] t103552 = true := by
  dsimp only [t103552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142651_ok]
  decide +kernel
def t103551 : CertTree := (.advance 4 6 t142650)
theorem t103551_ok : checkTreeNode 12 85 11 [1,5,0,9,4,7,0,3,0,8,2] [] [] t103551 = true := by
  dsimp only [t103551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142650_ok]
  decide +kernel
def t103550 : CertTree := (.advance 4 6 t142649)
theorem t103550_ok : checkTreeNode 12 85 11 [1,5,9,0,4,7,0,3,0,8,2] [] [] t103550 = true := by
  dsimp only [t103550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142649_ok]
  decide +kernel
def t103549 : CertTree := (.conflictDup 7 9 9 11)
theorem t103549_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,0,3,9,10,2] [] [] t103549 = true := by
  decide +kernel
def t103548 : CertTree := (.conflictDup 1 3 6 8)
theorem t103548_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,10,3,9,0,2] [] [] t103548 = true := by
  decide +kernel
def t103547 : CertTree := (.conflictDup 0 3 3 5)
theorem t103547_ok : checkTreeNode 12 85 11 [1,5,8,10,4,7,0,3,9,0,2] [] [] t103547 = true := by
  decide +kernel
def t103546 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t103546_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,0,3,9,0,2] [10] [] t103546 = true := by
  decide +kernel
def t103545 : CertTree := (.advance 3 5 t142648)
theorem t103545_ok : checkTreeNode 12 85 11 [1,5,0,7,4,0,0,3,9,8,2] [] [] t103545 = true := by
  dsimp only [t103545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142648_ok]
  decide +kernel
def t103544 : CertTree := (.advance 3 5 t142647)
theorem t103544_ok : checkTreeNode 12 85 11 [1,5,0,7,4,9,0,3,0,8,2] [] [] t103544 = true := by
  dsimp only [t103544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142647_ok]
  decide +kernel
def t65641 : CertTree := (.branch false t103575 [(2,t103576),(3,t103577),(5,t103578),(8,t103579)])
theorem t65641_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,8,3,0,7,2] [] [] t65641 = true := by
  dsimp only [t65641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103575_ok,t103576_ok,t103577_ok,t103578_ok,t103579_ok]
  decide +kernel
def t65640 : CertTree := (.branch false t103570 [(2,t103571),(3,t103572),(6,t103573),(8,t103574)])
theorem t65640_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,3,0,7,2] [] [] t65640 = true := by
  dsimp only [t65640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103570_ok,t103571_ok,t103572_ok,t103573_ok,t103574_ok]
  decide +kernel
def t65639 : CertTree := (.branch false t103565 [(2,t103566),(5,t103567),(6,t103568),(8,t103569)])
theorem t65639_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,3,0,7,2] [] [] t65639 = true := by
  dsimp only [t65639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103565_ok,t103566_ok,t103567_ok,t103568_ok,t103569_ok]
  decide +kernel
def t65638 : CertTree := (.branch false t103560 [(3,t103561),(5,t103562),(6,t103563),(8,t103564)])
theorem t65638_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,0,3,0,7,2] [] [] t65638 = true := by
  dsimp only [t65638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103560_ok,t103561_ok,t103562_ok,t103563_ok,t103564_ok]
  decide +kernel
def t65637 : CertTree := (.advance 7 9 t103559)
theorem t65637_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,3,7,9,2] [] [] t65637 = true := by
  dsimp only [t65637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103559_ok]
  decide +kernel
def t65636 : CertTree := (.conflictDup 4 6 6 8)
theorem t65636_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,9,3,7,0,2] [] [] t65636 = true := by
  decide +kernel
def t65635 : CertTree := (.advance 7 9 t103558)
theorem t65635_ok : checkTreeNode 12 85 10 [1,5,0,9,4,8,0,3,7,0,2] [] [] t65635 = true := by
  dsimp only [t65635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103558_ok]
  decide +kernel
def t65634 : CertTree := (.advance 7 9 t103557)
theorem t65634_ok : checkTreeNode 12 85 10 [1,5,9,0,4,8,0,3,7,0,2] [] [] t65634 = true := by
  dsimp only [t65634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103557_ok]
  decide +kernel
def t65633 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t65633_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,3,7,0,2] [9] [] t65633 = true := by
  decide +kernel
def t65632 : CertTree := (.advance 7 9 t103556)
theorem t65632_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,3,7,9,2] [] [] t65632 = true := by
  dsimp only [t65632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103556_ok]
  decide +kernel
def t65631 : CertTree := (.conflictDup 3 5 6 8)
theorem t65631_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,9,3,7,0,2] [] [] t65631 = true := by
  decide +kernel
def t65630 : CertTree := (.advance 7 9 t103555)
theorem t65630_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,0,3,7,0,2] [] [] t65630 = true := by
  dsimp only [t65630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103555_ok]
  decide +kernel
def t65629 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t65629_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,0,3,7,0,2] [] [] t65629 = true := by
  decide +kernel
def t65628 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t65628_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,3,7,0,2] [9] [] t65628 = true := by
  decide +kernel
def t65627 : CertTree := (.dual 10 [(1,p 0x4cf18c5162906),(3,p 0x113463142908)] [])
theorem t65627_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,0,3,7,9,2] [] [] t65627 = true := by
  decide +kernel
def t65626 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t65626_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,9,3,7,0,2] [] [] t65626 = true := by
  decide +kernel
def t65625 : CertTree := (.conflictDup 1 3 4 6)
theorem t65625_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,0,3,7,0,2] [] [] t65625 = true := by
  decide +kernel
def t65624 : CertTree := (.conflictDup 1 3 3 5)
theorem t65624_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,0,3,7,0,2] [] [] t65624 = true := by
  decide +kernel
def t65623 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t65623_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,0,3,7,0,2] [9] [] t65623 = true := by
  decide +kernel
def t65622 : CertTree := (.advance 6 8 t103554)
theorem t65622_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,3,0,9,2] [] [] t65622 = true := by
  dsimp only [t65622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103554_ok]
  decide +kernel
def t65621 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t65621_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,3,9,0,2] [] [] t65621 = true := by
  decide +kernel
def t65620 : CertTree := (.conflictDup 1 3 4 6)
theorem t65620_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,7,3,0,0,2] [] [] t65620 = true := by
  decide +kernel
def t65619 : CertTree := (.conflictDup 1 3 3 5)
theorem t65619_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,7,3,0,0,2] [] [] t65619 = true := by
  decide +kernel
def t65618 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t65618_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,3,0,0,2] [9] [] t65618 = true := by
  decide +kernel
def t65617 : CertTree := (.advance 9 11 t103553)
theorem t65617_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,0,3,9,8,2] [] [] t65617 = true := by
  dsimp only [t65617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103553_ok]
  decide +kernel
def t65616 : CertTree := (.advance 9 11 t103552)
theorem t65616_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,9,3,0,8,2] [] [] t65616 = true := by
  dsimp only [t65616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103552_ok]
  decide +kernel
def t65615 : CertTree := (.advance 9 11 t103551)
theorem t65615_ok : checkTreeNode 12 85 10 [1,5,0,9,4,7,0,3,0,8,2] [] [] t65615 = true := by
  dsimp only [t65615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103551_ok]
  decide +kernel
def t65614 : CertTree := (.advance 9 11 t103550)
theorem t65614_ok : checkTreeNode 12 85 10 [1,5,9,0,4,7,0,3,0,8,2] [] [] t65614 = true := by
  dsimp only [t65614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103550_ok]
  decide +kernel
def t65613 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t65613_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,0,3,0,8,2] [9] [] t65613 = true := by
  decide +kernel
def t65612 : CertTree := (.conflictDup 4 6 9 11)
theorem t65612_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,3,0,9,2] [] [] t65612 = true := by
  decide +kernel
def t65611 : CertTree := (.conflictDup 3 5 7 9)
theorem t65611_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,3,9,0,2] [] [] t65611 = true := by
  decide +kernel
def t65610 : CertTree := (.conflictDup 3 5 6 8)
theorem t65610_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,9,3,0,0,2] [] [] t65610 = true := by
  decide +kernel
def t65609 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t65609_ok : checkTreeNode 12 85 10 [1,5,9,8,4,7,0,3,0,0,2] [] [] t65609 = true := by
  decide +kernel
def t65608 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65608_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,3,0,0,2] [9] [] t65608 = true := by
  decide +kernel
def t65607 : CertTree := (.conflictDup 4 6 9 11)
theorem t65607_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,3,0,9,2] [] [] t65607 = true := by
  decide +kernel
def t65606 : CertTree := (.branch false t103546 [(3,t103547),(6,t103548),(9,t103549)])
theorem t65606_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,3,9,0,2] [] [] t65606 = true := by
  dsimp only [t65606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103546_ok,t103547_ok,t103548_ok,t103549_ok]
  decide +kernel
def t65605 : CertTree := (.dual 9998 [(714,p 0x5d72d2812938949868c41852082902),(2143,p 0x174c94a02108),(714,p 0xb5282108)] [])
theorem t65605_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,9,3,0,0,2] [] [] t65605 = true := by
  decide +kernel
def t65604 : CertTree := (.conflictDup 1 3 3 5)
theorem t65604_ok : checkTreeNode 12 85 10 [1,5,8,9,4,7,0,3,0,0,2] [] [] t65604 = true := by
  decide +kernel
def t65603 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65603_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,3,0,0,2] [9] [] t65603 = true := by
  decide +kernel
def t65602 : CertTree := (.advance 9 11 t103545)
theorem t65602_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,0,3,9,8,2] [] [] t65602 = true := by
  dsimp only [t65602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103545_ok]
  decide +kernel
def t65601 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t65601_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,9,3,0,8,2] [] [] t65601 = true := by
  decide +kernel
def t65600 : CertTree := (.advance 9 11 t103544)
theorem t65600_ok : checkTreeNode 12 85 10 [1,5,0,7,4,9,0,3,0,8,2] [] [] t65600 = true := by
  dsimp only [t65600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103544_ok]
  decide +kernel
def t65599 : CertTree := (.dual 10001 [(536,p 0x172d282e99062873103186),(357,p 0x172d282689062873103186),(357,p 0xb9694113c63143188)] [])
theorem t65599_ok : checkTreeNode 12 85 10 [1,5,9,7,4,0,0,3,0,8,2] [] [] t65599 = true := by
  decide +kernel
def t65598 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t65598_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,0,3,0,8,2] [9] [] t65598 = true := by
  decide +kernel
def t65597 : CertTree := (.conflictDup 3 5 9 11)
theorem t65597_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,3,0,9,2] [] [] t65597 = true := by
  decide +kernel
def t65596 : CertTree := (.conflictDup 4 6 7 9)
theorem t65596_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,3,9,0,2] [] [] t65596 = true := by
  decide +kernel
def t65595 : CertTree := (.conflictDup 4 6 6 8)
theorem t65595_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,9,3,0,0,2] [] [] t65595 = true := by
  decide +kernel
def t65594 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t65594_ok : checkTreeNode 12 85 10 [1,5,9,7,4,8,0,3,0,0,2] [] [] t65594 = true := by
  decide +kernel
def t65593 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65593_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,3,0,0,2] [9] [] t65593 = true := by
  decide +kernel
def t65592 : CertTree := (.conflictDup 1 3 7 9)
theorem t65592_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,3,9,8,2] [] [] t65592 = true := by
  decide +kernel
def t65591 : CertTree := (.conflictDup 1 3 6 8)
theorem t65591_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,9,3,0,8,2] [] [] t65591 = true := by
  decide +kernel
def t65590 : CertTree := (.conflictDup 0 3 4 6)
theorem t65590_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,0,3,0,8,2] [] [] t65590 = true := by
  decide +kernel
def t65589 : CertTree := (.conflictDup 0 3 3 5)
theorem t65589_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,0,3,0,8,2] [] [] t65589 = true := by
  decide +kernel
def t65588 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t65588_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,3,0,8,2] [9] [] t65588 = true := by
  decide +kernel
def t65587 : CertTree := (.conflictDup 7 9 9 11)
theorem t65587_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,3,8,9,2] [] [] t65587 = true := by
  decide +kernel
def t65586 : CertTree := (.conflictDup 1 3 6 8)
theorem t65586_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,9,3,8,0,2] [] [] t65586 = true := by
  decide +kernel
def t65585 : CertTree := (.conflictDup 0 3 4 6)
theorem t65585_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,0,3,8,0,2] [] [] t65585 = true := by
  decide +kernel
def t65584 : CertTree := (.conflictDup 0 3 3 5)
theorem t65584_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,0,3,8,0,2] [] [] t65584 = true := by
  decide +kernel
def t65583 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t65583_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,3,8,0,2] [9] [] t65583 = true := by
  decide +kernel
def t65582 : CertTree := (.conflictDup 6 8 9 11)
theorem t65582_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,3,0,9,2] [] [] t65582 = true := by
  decide +kernel
def t65581 : CertTree := (.conflictDup 1 3 7 9)
theorem t65581_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,3,9,0,2] [] [] t65581 = true := by
  decide +kernel
def t65580 : CertTree := (.conflictDup 0 3 4 6)
theorem t65580_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,8,3,0,0,2] [] [] t65580 = true := by
  decide +kernel
def t65579 : CertTree := (.conflictDup 0 3 3 5)
theorem t65579_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,8,3,0,0,2] [] [] t65579 = true := by
  decide +kernel
def t65578 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t65578_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,3,0,0,2] [9] [] t65578 = true := by
  decide +kernel
def t35228 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t35228_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,3,8,7,2] [] [] t35228 = true := by
  decide +kernel
def t35227 : CertTree := (.advance 9 11 t65641)
theorem t35227_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,3,0,7,2] [] [] t35227 = true := by
  dsimp only [t35227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65641_ok]
  decide +kernel
def t35226 : CertTree := (.advance 9 11 t65640)
theorem t35226_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,3,0,7,2] [] [] t35226 = true := by
  dsimp only [t35226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65640_ok]
  decide +kernel
def t35225 : CertTree := (.advance 9 11 t65639)
theorem t35225_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,3,0,7,2] [] [] t35225 = true := by
  dsimp only [t35225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65639_ok]
  decide +kernel
def t35224 : CertTree := (.advance 9 11 t65638)
theorem t35224_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,3,0,7,2] [] [] t35224 = true := by
  dsimp only [t35224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65638_ok]
  decide +kernel
def t35223 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t35223_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,3,0,7,2] [8] [] t35223 = true := by
  decide +kernel
def t35222 : CertTree := (.conflictDup 7 9 9 11)
theorem t35222_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,3,7,8,2] [] [] t35222 = true := by
  decide +kernel
def t35221 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35221_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,3,7,0,2] [] [] t35221 = true := by
  decide +kernel
def t35220 : CertTree := (.branch false t65633 [(2,t65634),(3,t65635),(6,t65636),(9,t65637)])
theorem t35220_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,3,7,0,2] [] [] t35220 = true := by
  dsimp only [t35220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65633_ok,t65634_ok,t65635_ok,t65636_ok,t65637_ok]
  decide +kernel
def t35219 : CertTree := (.branch false t65628 [(2,t65629),(5,t65630),(6,t65631),(9,t65632)])
theorem t35219_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,3,7,0,2] [] [] t35219 = true := by
  dsimp only [t35219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65628_ok,t65629_ok,t65630_ok,t65631_ok,t65632_ok]
  decide +kernel
def t35218 : CertTree := (.branch false t65623 [(3,t65624),(5,t65625),(6,t65626),(9,t65627)])
theorem t35218_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,3,7,0,2] [] [] t35218 = true := by
  dsimp only [t35218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65623_ok,t65624_ok,t65625_ok,t65626_ok,t65627_ok]
  decide +kernel
def t35217 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t35217_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,3,7,0,2] [8] [] t35217 = true := by
  decide +kernel
def t35216 : CertTree := (.conflictDup 6 8 9 11)
theorem t35216_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,3,0,8,2] [] [] t35216 = true := by
  decide +kernel
def t35215 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35215_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,3,8,0,2] [] [] t35215 = true := by
  decide +kernel
def t35214 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t35214_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,7,3,0,0,2] [] [] t35214 = true := by
  decide +kernel
def t35213 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t35213_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,7,3,0,0,2] [] [] t35213 = true := by
  decide +kernel
def t35212 : CertTree := (.branch false t65618 [(3,t65619),(5,t65620),(8,t65621),(9,t65622)])
theorem t35212_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,7,3,0,0,2] [] [] t35212 = true := by
  dsimp only [t35212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65618_ok,t65619_ok,t65620_ok,t65621_ok,t65622_ok]
  decide +kernel
def t35211 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t35211_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,3,0,0,2] [8] [] t35211 = true := by
  decide +kernel
def t35210 : CertTree := (.branch false t65613 [(2,t65614),(3,t65615),(6,t65616),(8,t65617)])
theorem t35210_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,3,0,8,2] [] [] t35210 = true := by
  dsimp only [t35210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65613_ok,t65614_ok,t65615_ok,t65616_ok,t65617_ok]
  decide +kernel
def t35209 : CertTree := (.conflictDup 4 6 7 9)
theorem t35209_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,3,8,0,2] [] [] t35209 = true := by
  decide +kernel
def t35208 : CertTree := (.conflictDup 4 6 6 8)
theorem t35208_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,8,3,0,0,2] [] [] t35208 = true := by
  decide +kernel
def t35207 : CertTree := (.branch false t65608 [(2,t65609),(6,t65610),(8,t65611),(9,t65612)])
theorem t35207_ok : checkTreeNode 12 85 9 [1,5,0,8,4,7,0,3,0,0,2] [] [] t35207 = true := by
  dsimp only [t35207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65608_ok,t65609_ok,t65610_ok,t65611_ok,t65612_ok]
  decide +kernel
def t35206 : CertTree := (.branch false t65603 [(3,t65604),(6,t65605),(8,t65606),(9,t65607)])
theorem t35206_ok : checkTreeNode 12 85 9 [1,5,8,0,4,7,0,3,0,0,2] [] [] t35206 = true := by
  dsimp only [t35206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65603_ok,t65604_ok,t65605_ok,t65606_ok,t65607_ok]
  decide +kernel
def t35205 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t35205_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,3,0,0,2] [8] [] t35205 = true := by
  decide +kernel
def t35204 : CertTree := (.branch false t65598 [(2,t65599),(5,t65600),(6,t65601),(8,t65602)])
theorem t35204_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,3,0,8,2] [] [] t35204 = true := by
  dsimp only [t35204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65598_ok,t65599_ok,t65600_ok,t65601_ok,t65602_ok]
  decide +kernel
def t35203 : CertTree := (.conflictDup 3 5 7 9)
theorem t35203_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,3,8,0,2] [] [] t35203 = true := by
  decide +kernel
def t35202 : CertTree := (.conflictDup 3 5 6 8)
theorem t35202_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,8,3,0,0,2] [] [] t35202 = true := by
  decide +kernel
def t35201 : CertTree := (.branch false t65593 [(2,t65594),(6,t65595),(8,t65596),(9,t65597)])
theorem t35201_ok : checkTreeNode 12 85 9 [1,5,0,7,4,8,0,3,0,0,2] [] [] t35201 = true := by
  dsimp only [t35201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65593_ok,t65594_ok,t65595_ok,t65596_ok,t65597_ok]
  decide +kernel
def t35200 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t35200_ok : checkTreeNode 12 85 9 [1,5,8,7,4,0,0,3,0,0,2] [] [] t35200 = true := by
  decide +kernel
def t35199 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t35199_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,3,0,0,2] [8] [] t35199 = true := by
  decide +kernel
def t35198 : CertTree := (.branch false t65588 [(3,t65589),(5,t65590),(6,t65591),(8,t65592)])
theorem t35198_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,3,0,8,2] [] [] t35198 = true := by
  dsimp only [t35198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65588_ok,t65589_ok,t65590_ok,t65591_ok,t65592_ok]
  decide +kernel
def t35197 : CertTree := (.branch false t65583 [(3,t65584),(5,t65585),(6,t65586),(9,t65587)])
theorem t35197_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,3,8,0,2] [] [] t35197 = true := by
  dsimp only [t35197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65583_ok,t65584_ok,t65585_ok,t65586_ok,t65587_ok]
  decide +kernel
def t35196 : CertTree := (.branch false t65578 [(3,t65579),(5,t65580),(8,t65581),(9,t65582)])
theorem t35196_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,8,3,0,0,2] [] [] t35196 = true := by
  dsimp only [t35196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65578_ok,t65579_ok,t65580_ok,t65581_ok,t65582_ok]
  decide +kernel
def t35195 : CertTree := (.conflictDup 1 3 4 6)
theorem t35195_ok : checkTreeNode 12 85 9 [1,5,7,0,4,8,0,3,0,0,2] [] [] t35195 = true := by
  decide +kernel
def t35194 : CertTree := (.conflictDup 1 3 3 5)
theorem t35194_ok : checkTreeNode 12 85 9 [1,5,7,8,4,0,0,3,0,0,2] [] [] t35194 = true := by
  decide +kernel
def t35193 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t35193_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,3,0,0,2] [8] [] t35193 = true := by
  decide +kernel
def t17810 : CertTree := (.branch false t35223 [(2,t35224),(3,t35225),(5,t35226),(6,t35227),(8,t35228)])
theorem t17810_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,3,0,7,2] [] [] t17810 = true := by
  dsimp only [t17810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35223_ok,t35224_ok,t35225_ok,t35226_ok,t35227_ok,t35228_ok]
  decide +kernel
def t17809 : CertTree := (.branch false t35217 [(2,t35218),(3,t35219),(5,t35220),(6,t35221),(9,t35222)])
theorem t17809_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,3,7,0,2] [] [] t17809 = true := by
  dsimp only [t17809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35217_ok,t35218_ok,t35219_ok,t35220_ok,t35221_ok,t35222_ok]
  decide +kernel
def t17808 : CertTree := (.branch false t35211 [(2,t35212),(3,t35213),(5,t35214),(8,t35215),(9,t35216)])
theorem t17808_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,7,3,0,0,2] [] [] t17808 = true := by
  dsimp only [t17808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35211_ok,t35212_ok,t35213_ok,t35214_ok,t35215_ok,t35216_ok]
  decide +kernel
def t17807 : CertTree := (.branch false t35205 [(2,t35206),(3,t35207),(6,t35208),(8,t35209),(9,t35210)])
theorem t17807_ok : checkTreeNode 12 85 8 [1,5,0,0,4,7,0,3,0,0,2] [] [] t17807 = true := by
  dsimp only [t17807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35205_ok,t35206_ok,t35207_ok,t35208_ok,t35209_ok,t35210_ok]
  decide +kernel
def t17806 : CertTree := (.branch false t35199 [(2,t35200),(5,t35201),(6,t35202),(8,t35203),(9,t35204)])
theorem t17806_ok : checkTreeNode 12 85 8 [1,5,0,7,4,0,0,3,0,0,2] [] [] t17806 = true := by
  dsimp only [t17806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35199_ok,t35200_ok,t35201_ok,t35202_ok,t35203_ok,t35204_ok]
  decide +kernel
def t17805 : CertTree := (.branch false t35193 [(3,t35194),(5,t35195),(6,t35196),(8,t35197),(9,t35198)])
theorem t17805_ok : checkTreeNode 12 85 8 [1,5,7,0,4,0,0,3,0,0,2] [] [] t17805 = true := by
  dsimp only [t17805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35193_ok,t35194_ok,t35195_ok,t35196_ok,t35197_ok,t35198_ok]
  decide +kernel
def t17804 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t17804_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,3,0,0,2] [7] [] t17804 = true := by
  decide +kernel
def t8317 : CertTree := (.branch false t17804 [(2,t17805),(3,t17806),(5,t17807),(6,t17808),(8,t17809),(9,t17810)])
theorem t8317_ok : checkTreeNode 12 85 7 [1,5,0,0,4,0,0,3,0,0,2] [] [] t8317 = true := by
  dsimp only [t8317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17804_ok,t17805_ok,t17806_ok,t17807_ok,t17808_ok,t17809_ok,t17810_ok]
  decide +kernel
def t3142 : CertTree := (.advance 0 2 t8317)
theorem t3142_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,0,3,0,0,2] [] [] t3142 = true := by
  dsimp only [t3142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8317_ok]
  decide +kernel
end Pure12L85
