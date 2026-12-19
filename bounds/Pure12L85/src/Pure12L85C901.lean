import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207472 : CertTree := (.conflictDup 2 4 8 11)
theorem t207472_ok : checkTreeNode 12 85 15 [4,1,14,3,10,12,7,11,9,6,2] [] [] t207472 = true := by
  decide +kernel
def t207471 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207471_ok : checkTreeNode 12 85 15 [4,1,0,3,10,12,7,11,9,6,2] [14] [] t207471 = true := by
  decide +kernel
def t200438 : CertTree := (.branch false t207471 [(2,t207472)])
theorem t200438_ok : checkTreeNode 12 85 14 [4,1,0,3,10,12,7,11,9,6,2] [] [] t200438 = true := by
  dsimp only [t200438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207471_ok,t207472_ok]
  decide +kernel
def t200437 : CertTree := (.conflictDup 3 6 7 9)
theorem t200437_ok : checkTreeNode 12 85 14 [4,1,0,3,9,11,7,10,13,6,2] [] [] t200437 = true := by
  decide +kernel
def t200436 : CertTree := (.conflictDup 1 4 6 8)
theorem t200436_ok : checkTreeNode 12 85 14 [4,1,13,3,9,11,7,10,0,6,2] [] [] t200436 = true := by
  decide +kernel
def t200435 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200435_ok : checkTreeNode 12 85 14 [4,1,0,3,9,11,7,10,0,6,2] [13] [] t200435 = true := by
  decide +kernel
def t200434 : CertTree := (.conflictDup 4 6 8 10)
theorem t200434_ok : checkTreeNode 12 85 14 [4,1,0,3,9,10,7,11,13,6,2] [] [] t200434 = true := by
  decide +kernel
def t200433 : CertTree := (.conflictDup 0 3 6 8)
theorem t200433_ok : checkTreeNode 12 85 14 [4,1,13,3,9,10,7,11,0,6,2] [] [] t200433 = true := by
  decide +kernel
def t200432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200432_ok : checkTreeNode 12 85 14 [4,1,0,3,9,10,7,11,0,6,2] [13] [] t200432 = true := by
  decide +kernel
def t200431 : CertTree := (.conflictDup 6 8 8 11)
theorem t200431_ok : checkTreeNode 12 85 14 [4,1,0,3,9,7,11,10,13,6,2] [] [] t200431 = true := by
  decide +kernel
def t200430 : CertTree := (.conflictDup 0 4 6 8)
theorem t200430_ok : checkTreeNode 12 85 14 [4,1,13,3,9,7,11,10,0,6,2] [] [] t200430 = true := by
  decide +kernel
def t200429 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200429_ok : checkTreeNode 12 85 14 [4,1,0,3,9,7,11,10,0,6,2] [13] [] t200429 = true := by
  decide +kernel
def t200428 : CertTree := (.conflictDup 6 8 8 11)
theorem t200428_ok : checkTreeNode 12 85 14 [4,1,0,3,9,7,10,11,13,6,2] [] [] t200428 = true := by
  decide +kernel
def t200427 : CertTree := (.conflictDup 0 4 6 8)
theorem t200427_ok : checkTreeNode 12 85 14 [4,1,13,3,9,7,10,11,0,6,2] [] [] t200427 = true := by
  decide +kernel
def t200426 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200426_ok : checkTreeNode 12 85 14 [4,1,0,3,9,7,10,11,0,6,2] [13] [] t200426 = true := by
  decide +kernel
def t200203 : CertTree := (.conflictDup 4 6 8 10)
theorem t200203_ok : checkTreeNode 12 85 14 [3,1,0,11,9,10,7,5,13,6,2] [] [] t200203 = true := by
  decide +kernel
def t200202 : CertTree := (.conflictDup 0 3 5 7)
theorem t200202_ok : checkTreeNode 12 85 14 [3,1,13,11,9,10,7,5,0,6,2] [] [] t200202 = true := by
  decide +kernel
def t200201 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200201_ok : checkTreeNode 12 85 14 [3,1,0,11,9,10,7,5,0,6,2] [13] [] t200201 = true := by
  decide +kernel
def t200200 : CertTree := (.conflictDup 3 5 8 10)
theorem t200200_ok : checkTreeNode 12 85 14 [3,1,0,10,9,11,7,5,13,6,2] [] [] t200200 = true := by
  decide +kernel
def t200199 : CertTree := (.conflictDup 2 4 5 8)
theorem t200199_ok : checkTreeNode 12 85 14 [3,1,13,10,9,11,7,5,0,6,2] [] [] t200199 = true := by
  decide +kernel
def t200198 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200198_ok : checkTreeNode 12 85 14 [3,1,0,10,9,11,7,5,0,6,2] [13] [] t200198 = true := by
  decide +kernel
def t200197 : CertTree := (.conflictDup 4 6 8 11)
theorem t200197_ok : checkTreeNode 12 85 14 [3,1,0,9,11,10,7,5,13,6,2] [] [] t200197 = true := by
  decide +kernel
def t200196 : CertTree := (.conflictDup 2 4 5 8)
theorem t200196_ok : checkTreeNode 12 85 14 [3,1,13,9,11,10,7,5,0,6,2] [] [] t200196 = true := by
  decide +kernel
def t200195 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200195_ok : checkTreeNode 12 85 14 [3,1,0,9,11,10,7,5,0,6,2] [13] [] t200195 = true := by
  decide +kernel
def t200194 : CertTree := (.conflictDup 4 6 8 11)
theorem t200194_ok : checkTreeNode 12 85 14 [3,1,0,9,10,11,7,5,13,6,2] [] [] t200194 = true := by
  decide +kernel
def t200193 : CertTree := (.conflictDup 1 4 5 8)
theorem t200193_ok : checkTreeNode 12 85 14 [3,1,13,9,10,11,7,5,0,6,2] [] [] t200193 = true := by
  decide +kernel
def t200192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200192_ok : checkTreeNode 12 85 14 [3,1,0,9,10,11,7,5,0,6,2] [13] [] t200192 = true := by
  decide +kernel
def t184034 : CertTree := (.advance 3 5 t200438)
theorem t184034_ok : checkTreeNode 12 85 13 [4,1,0,3,10,12,7,11,9,6,2] [] [] t184034 = true := by
  dsimp only [t184034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200438_ok]
  decide +kernel
def t184033 : CertTree := (.conflictDup 0 3 8 11)
theorem t184033_ok : checkTreeNode 12 85 13 [4,1,12,3,10,0,7,11,9,6,2] [] [] t184033 = true := by
  decide +kernel
def t184032 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184032_ok : checkTreeNode 12 85 13 [4,1,0,3,10,0,7,11,9,6,2] [12] [] t184032 = true := by
  decide +kernel
def t184031 : CertTree := (.conflictDup 4 6 7 9)
theorem t184031_ok : checkTreeNode 12 85 13 [4,1,0,3,10,11,7,12,9,6,2] [] [] t184031 = true := by
  decide +kernel
def t184030 : CertTree := (.conflictDup 0 3 8 11)
theorem t184030_ok : checkTreeNode 12 85 13 [4,1,12,3,10,11,7,0,9,6,2] [] [] t184030 = true := by
  decide +kernel
def t184029 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184029_ok : checkTreeNode 12 85 13 [4,1,0,3,10,11,7,0,9,6,2] [12] [] t184029 = true := by
  decide +kernel
def t184028 : CertTree := (.conflictDup 4 6 7 9)
theorem t184028_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,7,9,12,6,2] [] [] t184028 = true := by
  decide +kernel
def t184027 : CertTree := (.conflictDup 1 4 6 8)
theorem t184027_ok : checkTreeNode 12 85 13 [4,1,12,3,11,10,7,9,0,6,2] [] [] t184027 = true := by
  decide +kernel
def t184026 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184026_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,7,9,0,6,2] [12] [] t184026 = true := by
  decide +kernel
def t184025 : CertTree := (.conflictDup 5 7 8 11)
theorem t184025_ok : checkTreeNode 12 85 13 [4,1,0,3,10,12,7,9,11,6,2] [] [] t184025 = true := by
  decide +kernel
def t184024 : CertTree := (.conflictDup 0 3 8 10)
theorem t184024_ok : checkTreeNode 12 85 13 [4,1,12,3,10,0,7,9,11,6,2] [] [] t184024 = true := by
  decide +kernel
def t184023 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184023_ok : checkTreeNode 12 85 13 [4,1,0,3,10,0,7,9,11,6,2] [12] [] t184023 = true := by
  decide +kernel
def t184022 : CertTree := (.conflictDup 5 7 8 10)
theorem t184022_ok : checkTreeNode 12 85 13 [4,1,0,3,10,11,7,9,12,6,2] [] [] t184022 = true := by
  decide +kernel
def t184021 : CertTree := (.conflictDup 1 4 6 8)
theorem t184021_ok : checkTreeNode 12 85 13 [4,1,12,3,10,11,7,9,0,6,2] [] [] t184021 = true := by
  decide +kernel
def t184020 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184020_ok : checkTreeNode 12 85 13 [4,1,0,3,10,11,7,9,0,6,2] [12] [] t184020 = true := by
  decide +kernel
def t184019 : CertTree := (.conflictDup 4 6 8 11)
theorem t184019_ok : checkTreeNode 12 85 13 [4,1,0,3,11,9,7,10,12,6,2] [] [] t184019 = true := by
  decide +kernel
def t184018 : CertTree := (.conflictDup 0 3 6 8)
theorem t184018_ok : checkTreeNode 12 85 13 [4,1,12,3,11,9,7,10,0,6,2] [] [] t184018 = true := by
  decide +kernel
def t184017 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184017_ok : checkTreeNode 12 85 13 [4,1,0,3,11,9,7,10,0,6,2] [12] [] t184017 = true := by
  decide +kernel
def t184016 : CertTree := (.conflictDup 6 8 8 10)
theorem t184016_ok : checkTreeNode 12 85 13 [4,1,0,3,10,9,7,11,12,6,2] [] [] t184016 = true := by
  decide +kernel
def t184015 : CertTree := (.conflictDup 1 4 5 7)
theorem t184015_ok : checkTreeNode 12 85 13 [4,1,12,3,10,9,7,11,0,6,2] [] [] t184015 = true := by
  decide +kernel
def t184014 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184014_ok : checkTreeNode 12 85 13 [4,1,0,3,10,9,7,11,0,6,2] [12] [] t184014 = true := by
  decide +kernel
def t184013 : CertTree := (.branch false t200435 [(2,t200436),(8,t200437)])
theorem t184013_ok : checkTreeNode 12 85 13 [4,1,0,3,9,11,7,10,0,6,2] [] [] t184013 = true := by
  dsimp only [t184013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200435_ok,t200436_ok,t200437_ok]
  decide +kernel
def t184012 : CertTree := (.branch false t200432 [(2,t200433),(8,t200434)])
theorem t184012_ok : checkTreeNode 12 85 13 [4,1,0,3,9,10,7,11,0,6,2] [] [] t184012 = true := by
  dsimp only [t184012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200432_ok,t200433_ok,t200434_ok]
  decide +kernel
def t184011 : CertTree := (.conflictDup 3 5 8 10)
theorem t184011_ok : checkTreeNode 12 85 13 [4,1,0,3,12,7,11,10,9,6,2] [] [] t184011 = true := by
  decide +kernel
def t184010 : CertTree := (.conflictDup 0 3 8 11)
theorem t184010_ok : checkTreeNode 12 85 13 [4,1,12,3,0,7,11,10,9,6,2] [] [] t184010 = true := by
  decide +kernel
def t184009 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184009_ok : checkTreeNode 12 85 13 [4,1,0,3,0,7,11,10,9,6,2] [12] [] t184009 = true := by
  decide +kernel
def t184008 : CertTree := (.conflictDup 5 7 7 9)
theorem t184008_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,12,10,9,6,2] [] [] t184008 = true := by
  decide +kernel
def t184007 : CertTree := (.conflictDup 0 3 8 11)
theorem t184007_ok : checkTreeNode 12 85 13 [4,1,12,3,11,7,0,10,9,6,2] [] [] t184007 = true := by
  decide +kernel
def t184006 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184006_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,0,10,9,6,2] [12] [] t184006 = true := by
  decide +kernel
def t184005 : CertTree := (.conflictDup 4 6 8 10)
theorem t184005_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,10,9,12,6,2] [] [] t184005 = true := by
  decide +kernel
def t184004 : CertTree := (.conflictDup 2 5 5 8)
theorem t184004_ok : checkTreeNode 12 85 13 [4,1,12,3,11,7,10,9,0,6,2] [] [] t184004 = true := by
  decide +kernel
def t184003 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184003_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,10,9,0,6,2] [12] [] t184003 = true := by
  decide +kernel
def t184002 : CertTree := (.conflictDup 4 6 8 10)
theorem t184002_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,9,10,12,6,2] [] [] t184002 = true := by
  decide +kernel
def t184001 : CertTree := (.conflictDup 2 5 5 8)
theorem t184001_ok : checkTreeNode 12 85 13 [4,1,12,3,11,7,9,10,0,6,2] [] [] t184001 = true := by
  decide +kernel
def t184000 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184000_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,9,10,0,6,2] [12] [] t184000 = true := by
  decide +kernel
def t183999 : CertTree := (.branch false t200429 [(2,t200430),(8,t200431)])
theorem t183999_ok : checkTreeNode 12 85 13 [4,1,0,3,9,7,11,10,0,6,2] [] [] t183999 = true := by
  dsimp only [t183999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200429_ok,t200430_ok,t200431_ok]
  decide +kernel
def t183998 : CertTree := (.branch false t200426 [(2,t200427),(8,t200428)])
theorem t183998_ok : checkTreeNode 12 85 13 [4,1,0,3,9,7,10,11,0,6,2] [] [] t183998 = true := by
  dsimp only [t183998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200426_ok,t200427_ok,t200428_ok]
  decide +kernel
def t183284 : CertTree := (.branch false t200201 [(2,t200202),(8,t200203)])
theorem t183284_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,7,5,0,6,2] [] [] t183284 = true := by
  dsimp only [t183284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200201_ok,t200202_ok,t200203_ok]
  decide +kernel
def t183283 : CertTree := (.branch false t200198 [(2,t200199),(8,t200200)])
theorem t183283_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,7,5,0,6,2] [] [] t183283 = true := by
  dsimp only [t183283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200198_ok,t200199_ok,t200200_ok]
  decide +kernel
def t183282 : CertTree := (.branch false t200195 [(2,t200196),(8,t200197)])
theorem t183282_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,7,5,0,6,2] [] [] t183282 = true := by
  dsimp only [t183282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200195_ok,t200196_ok,t200197_ok]
  decide +kernel
def t183281 : CertTree := (.branch false t200192 [(2,t200193),(8,t200194)])
theorem t183281_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,7,5,0,6,2] [] [] t183281 = true := by
  dsimp only [t183281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200192_ok,t200193_ok,t200194_ok]
  decide +kernel
def t154377 : CertTree := (.branch false t184032 [(2,t184033),(5,t184034)])
theorem t154377_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,7,11,9,6,2] [] [] t154377 = true := by
  dsimp only [t154377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184032_ok,t184033_ok,t184034_ok]
  decide +kernel
def t154376 : CertTree := (.branch false t184029 [(2,t184030),(7,t184031)])
theorem t154376_ok : checkTreeNode 12 85 12 [4,1,0,3,10,11,7,0,9,6,2] [] [] t154376 = true := by
  dsimp only [t154376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184029_ok,t184030_ok,t184031_ok]
  decide +kernel
def t154375 : CertTree := (.conflictDup 1 4 8 10)
theorem t154375_ok : checkTreeNode 12 85 12 [4,1,11,3,10,0,7,0,9,6,2] [] [] t154375 = true := by
  decide +kernel
def t154374 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154374_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,7,0,9,6,2] [11] [] t154374 = true := by
  decide +kernel
def t154373 : CertTree := (.conflictDup 5 7 8 10)
theorem t154373_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,7,9,11,6,2] [] [] t154373 = true := by
  decide +kernel
def t154372 : CertTree := (.branch false t184026 [(2,t184027),(8,t184028)])
theorem t154372_ok : checkTreeNode 12 85 12 [4,1,0,3,11,10,7,9,0,6,2] [] [] t154372 = true := by
  dsimp only [t154372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184026_ok,t184027_ok,t184028_ok]
  decide +kernel
def t154371 : CertTree := (.conflictDup 0 3 6 8)
theorem t154371_ok : checkTreeNode 12 85 12 [4,1,11,3,0,10,7,9,0,6,2] [] [] t154371 = true := by
  decide +kernel
def t154370 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154370_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,7,9,0,6,2] [11] [] t154370 = true := by
  decide +kernel
def t154369 : CertTree := (.branch false t184023 [(2,t184024),(5,t184025)])
theorem t154369_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,7,9,11,6,2] [] [] t154369 = true := by
  dsimp only [t154369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184023_ok,t184024_ok,t184025_ok]
  decide +kernel
def t154368 : CertTree := (.branch false t184020 [(2,t184021),(8,t184022)])
theorem t154368_ok : checkTreeNode 12 85 12 [4,1,0,3,10,11,7,9,0,6,2] [] [] t154368 = true := by
  dsimp only [t154368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184020_ok,t184021_ok,t184022_ok]
  decide +kernel
def t154367 : CertTree := (.conflictDup 0 3 6 8)
theorem t154367_ok : checkTreeNode 12 85 12 [4,1,11,3,10,0,7,9,0,6,2] [] [] t154367 = true := by
  decide +kernel
def t154366 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154366_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,7,9,0,6,2] [11] [] t154366 = true := by
  decide +kernel
def t154365 : CertTree := (.conflictDup 6 8 8 10)
theorem t154365_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,7,10,11,6,2] [] [] t154365 = true := by
  decide +kernel
def t154364 : CertTree := (.branch false t184017 [(2,t184018),(8,t184019)])
theorem t154364_ok : checkTreeNode 12 85 12 [4,1,0,3,11,9,7,10,0,6,2] [] [] t154364 = true := by
  dsimp only [t154364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184017_ok,t184018_ok,t184019_ok]
  decide +kernel
def t154363 : CertTree := (.conflictDup 0 3 5 7)
theorem t154363_ok : checkTreeNode 12 85 12 [4,1,11,3,0,9,7,10,0,6,2] [] [] t154363 = true := by
  decide +kernel
def t154362 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154362_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,7,10,0,6,2] [11] [] t154362 = true := by
  decide +kernel
def t154361 : CertTree := (.conflictDup 4 6 8 11)
theorem t154361_ok : checkTreeNode 12 85 12 [4,1,0,3,10,9,7,0,11,6,2] [] [] t154361 = true := by
  decide +kernel
def t154360 : CertTree := (.branch false t184014 [(2,t184015),(8,t184016)])
theorem t154360_ok : checkTreeNode 12 85 12 [4,1,0,3,10,9,7,11,0,6,2] [] [] t154360 = true := by
  dsimp only [t154360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184014_ok,t184015_ok,t184016_ok]
  decide +kernel
def t154359 : CertTree := (.conflictDup 0 3 5 7)
theorem t154359_ok : checkTreeNode 12 85 12 [4,1,11,3,10,9,7,0,0,6,2] [] [] t154359 = true := by
  decide +kernel
def t154358 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154358_ok : checkTreeNode 12 85 12 [4,1,0,3,10,9,7,0,0,6,2] [11] [] t154358 = true := by
  decide +kernel
def t154357 : CertTree := (.conflictDup 6 8 8 11)
theorem t154357_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,7,11,10,6,2] [] [] t154357 = true := by
  decide +kernel
def t154356 : CertTree := (.conflictDup 5 7 8 11)
theorem t154356_ok : checkTreeNode 12 85 12 [4,1,0,3,9,11,7,0,10,6,2] [] [] t154356 = true := by
  decide +kernel
def t154355 : CertTree := (.conflictDup 0 3 8 10)
theorem t154355_ok : checkTreeNode 12 85 12 [4,1,11,3,9,0,7,0,10,6,2] [] [] t154355 = true := by
  decide +kernel
def t154354 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154354_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,7,0,10,6,2] [11] [] t154354 = true := by
  decide +kernel
def t154353 : CertTree := (.conflictDup 6 8 8 10)
theorem t154353_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,7,10,11,6,2] [] [] t154353 = true := by
  decide +kernel
def t154352 : CertTree := (.advance 3 5 t184013)
theorem t154352_ok : checkTreeNode 12 85 12 [4,1,0,3,9,11,7,10,0,6,2] [] [] t154352 = true := by
  dsimp only [t154352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184013_ok]
  decide +kernel
def t154351 : CertTree := (.conflictDup 1 3 3 5)
theorem t154351_ok : checkTreeNode 12 85 12 [4,1,11,3,9,0,7,10,0,6,2] [] [] t154351 = true := by
  decide +kernel
def t154350 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154350_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,7,10,0,6,2] [11] [] t154350 = true := by
  decide +kernel
def t154349 : CertTree := (.conflictDup 4 6 8 11)
theorem t154349_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,7,0,11,6,2] [] [] t154349 = true := by
  decide +kernel
def t154348 : CertTree := (.advance 3 5 t184012)
theorem t154348_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,7,11,0,6,2] [] [] t154348 = true := by
  dsimp only [t154348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184012_ok]
  decide +kernel
def t154347 : CertTree := (.conflictDup 0 4 4 6)
theorem t154347_ok : checkTreeNode 12 85 12 [4,1,11,3,9,10,7,0,0,6,2] [] [] t154347 = true := by
  decide +kernel
def t154346 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154346_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,7,0,0,6,2] [11] [] t154346 = true := by
  decide +kernel
def t154345 : CertTree := (.branch false t184009 [(2,t184010),(4,t184011)])
theorem t154345_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,11,10,9,6,2] [] [] t154345 = true := by
  dsimp only [t154345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184009_ok,t184010_ok,t184011_ok]
  decide +kernel
def t154344 : CertTree := (.branch false t184006 [(2,t184007),(6,t184008)])
theorem t154344_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,0,10,9,6,2] [] [] t154344 = true := by
  dsimp only [t154344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184006_ok,t184007_ok,t184008_ok]
  decide +kernel
def t154343 : CertTree := (.conflictDup 1 4 8 10)
theorem t154343_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,0,10,9,6,2] [] [] t154343 = true := by
  decide +kernel
def t154342 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154342_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,0,10,9,6,2] [11] [] t154342 = true := by
  decide +kernel
def t154341 : CertTree := (.conflictDup 5 7 8 11)
theorem t154341_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,11,9,10,6,2] [] [] t154341 = true := by
  decide +kernel
def t154340 : CertTree := (.conflictDup 4 6 8 11)
theorem t154340_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,0,9,10,6,2] [] [] t154340 = true := by
  decide +kernel
def t154339 : CertTree := (.conflictDup 0 3 8 10)
theorem t154339_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,0,9,10,6,2] [] [] t154339 = true := by
  decide +kernel
def t154338 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154338_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,0,9,10,6,2] [11] [] t154338 = true := by
  decide +kernel
def t154337 : CertTree := (.conflictDup 6 8 8 11)
theorem t154337_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,10,9,11,6,2] [] [] t154337 = true := by
  decide +kernel
def t154336 : CertTree := (.branch false t184003 [(2,t184004),(8,t184005)])
theorem t154336_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,10,9,0,6,2] [] [] t154336 = true := by
  dsimp only [t154336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184003_ok,t184004_ok,t184005_ok]
  decide +kernel
def t154335 : CertTree := (.conflictDup 0 4 6 8)
theorem t154335_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,10,9,0,6,2] [] [] t154335 = true := by
  decide +kernel
def t154334 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154334_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,10,9,0,6,2] [11] [] t154334 = true := by
  decide +kernel
def t154333 : CertTree := (.conflictDup 4 6 8 10)
theorem t154333_ok : checkTreeNode 12 85 12 [4,1,0,3,10,7,0,9,11,6,2] [] [] t154333 = true := by
  decide +kernel
def t154332 : CertTree := (.conflictDup 3 6 6 8)
theorem t154332_ok : checkTreeNode 12 85 12 [4,1,0,3,10,7,11,9,0,6,2] [] [] t154332 = true := by
  decide +kernel
def t154331 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t154331_ok : checkTreeNode 12 85 12 [4,1,11,3,10,7,0,9,0,6,2] [] [] t154331 = true := by
  decide +kernel
def t154330 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154330_ok : checkTreeNode 12 85 12 [4,1,0,3,10,7,0,9,0,6,2] [11] [] t154330 = true := by
  decide +kernel
def t154329 : CertTree := (.conflictDup 6 8 8 11)
theorem t154329_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,9,10,11,6,2] [] [] t154329 = true := by
  decide +kernel
def t154328 : CertTree := (.branch false t184000 [(2,t184001),(8,t184002)])
theorem t154328_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,9,10,0,6,2] [] [] t154328 = true := by
  dsimp only [t154328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184000_ok,t184001_ok,t184002_ok]
  decide +kernel
def t154327 : CertTree := (.conflictDup 0 4 6 8)
theorem t154327_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,9,10,0,6,2] [] [] t154327 = true := by
  decide +kernel
def t154326 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154326_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,9,10,0,6,2] [11] [] t154326 = true := by
  decide +kernel
def t154325 : CertTree := (.conflictDup 4 6 8 10)
theorem t154325_ok : checkTreeNode 12 85 12 [4,1,0,3,10,7,9,0,11,6,2] [] [] t154325 = true := by
  decide +kernel
def t154324 : CertTree := (.conflictDup 3 6 6 8)
theorem t154324_ok : checkTreeNode 12 85 12 [4,1,0,3,10,7,9,11,0,6,2] [] [] t154324 = true := by
  decide +kernel
def t154323 : CertTree := (.conflictDup 0 3 5 7)
theorem t154323_ok : checkTreeNode 12 85 12 [4,1,11,3,10,7,9,0,0,6,2] [] [] t154323 = true := by
  decide +kernel
def t154322 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154322_ok : checkTreeNode 12 85 12 [4,1,0,3,10,7,9,0,0,6,2] [11] [] t154322 = true := by
  decide +kernel
def t154321 : CertTree := (.conflictDup 3 6 8 11)
theorem t154321_ok : checkTreeNode 12 85 12 [4,1,0,3,9,7,0,10,11,6,2] [] [] t154321 = true := by
  decide +kernel
def t154320 : CertTree := (.advance 3 5 t183999)
theorem t154320_ok : checkTreeNode 12 85 12 [4,1,0,3,9,7,11,10,0,6,2] [] [] t154320 = true := by
  dsimp only [t154320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183999_ok]
  decide +kernel
def t154319 : CertTree := (.conflictDup 0 3 4 6)
theorem t154319_ok : checkTreeNode 12 85 12 [4,1,11,3,9,7,0,10,0,6,2] [] [] t154319 = true := by
  decide +kernel
def t154318 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154318_ok : checkTreeNode 12 85 12 [4,1,0,3,9,7,0,10,0,6,2] [11] [] t154318 = true := by
  decide +kernel
def t154317 : CertTree := (.conflictDup 3 6 8 11)
theorem t154317_ok : checkTreeNode 12 85 12 [4,1,0,3,9,7,10,0,11,6,2] [] [] t154317 = true := by
  decide +kernel
def t154316 : CertTree := (.advance 3 5 t183998)
theorem t154316_ok : checkTreeNode 12 85 12 [4,1,0,3,9,7,10,11,0,6,2] [] [] t154316 = true := by
  dsimp only [t154316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183998_ok]
  decide +kernel
def t154315 : CertTree := (.conflictDup 0 3 4 6)
theorem t154315_ok : checkTreeNode 12 85 12 [4,1,11,3,9,7,10,0,0,6,2] [] [] t154315 = true := by
  decide +kernel
def t154314 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154314_ok : checkTreeNode 12 85 12 [4,1,0,3,9,7,10,0,0,6,2] [11] [] t154314 = true := by
  decide +kernel
def t153296 : CertTree := (.conflictDup 4 6 8 11)
theorem t153296_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,7,5,11,6,2] [] [] t153296 = true := by
  decide +kernel
def t153295 : CertTree := (.conflictDup 3 5 5 8)
theorem t153295_ok : checkTreeNode 12 85 12 [3,1,0,11,10,9,7,5,0,6,2] [] [] t153295 = true := by
  decide +kernel
def t153294 : CertTree := (.conflictDup 1 3 6 8)
theorem t153294_ok : checkTreeNode 12 85 12 [3,1,11,0,10,9,7,5,0,6,2] [] [] t153294 = true := by
  decide +kernel
def t153293 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153293_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,7,5,0,6,2] [11] [] t153293 = true := by
  decide +kernel
def t153292 : CertTree := (.conflictDup 5 7 7 9)
theorem t153292_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,7,5,11,6,2] [] [] t153292 = true := by
  decide +kernel
def t153291 : CertTree := (.conflictDup 3 5 5 8)
theorem t153291_ok : checkTreeNode 12 85 12 [3,1,0,10,11,9,7,5,0,6,2] [] [] t153291 = true := by
  decide +kernel
def t153290 : CertTree := (.conflictDup 1 3 6 8)
theorem t153290_ok : checkTreeNode 12 85 12 [3,1,11,10,0,9,7,5,0,6,2] [] [] t153290 = true := by
  decide +kernel
def t153289 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153289_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,7,5,0,6,2] [11] [] t153289 = true := by
  decide +kernel
def t153288 : CertTree := (.conflictDup 4 6 8 11)
theorem t153288_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,7,5,11,6,2] [] [] t153288 = true := by
  decide +kernel
def t153287 : CertTree := (.advance 6 8 t183284)
theorem t153287_ok : checkTreeNode 12 85 12 [3,1,0,11,9,10,7,5,0,6,2] [] [] t153287 = true := by
  dsimp only [t153287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183284_ok]
  decide +kernel
def t153286 : CertTree := (.conflictDup 1 3 6 8)
theorem t153286_ok : checkTreeNode 12 85 12 [3,1,11,0,9,10,7,5,0,6,2] [] [] t153286 = true := by
  decide +kernel
def t153285 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153285_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,7,5,0,6,2] [11] [] t153285 = true := by
  decide +kernel
def t153284 : CertTree := (.conflictDup 3 5 8 11)
theorem t153284_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,7,5,11,6,2] [] [] t153284 = true := by
  decide +kernel
def t153283 : CertTree := (.advance 6 8 t183283)
theorem t153283_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,7,5,0,6,2] [] [] t153283 = true := by
  dsimp only [t153283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183283_ok]
  decide +kernel
def t153282 : CertTree := (.conflictDup 1 3 6 8)
theorem t153282_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,7,5,0,6,2] [] [] t153282 = true := by
  decide +kernel
def t153281 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153281_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,7,5,0,6,2] [11] [] t153281 = true := by
  decide +kernel
def t153280 : CertTree := (.conflictDup 5 7 8 10)
theorem t153280_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,7,5,11,6,2] [] [] t153280 = true := by
  decide +kernel
def t153279 : CertTree := (.advance 6 8 t183282)
theorem t153279_ok : checkTreeNode 12 85 12 [3,1,0,9,11,10,7,5,0,6,2] [] [] t153279 = true := by
  dsimp only [t153279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183282_ok]
  decide +kernel
def t153278 : CertTree := (.conflictDup 1 3 6 8)
theorem t153278_ok : checkTreeNode 12 85 12 [3,1,11,9,0,10,7,5,0,6,2] [] [] t153278 = true := by
  decide +kernel
def t153277 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153277_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,7,5,0,6,2] [11] [] t153277 = true := by
  decide +kernel
def t153276 : CertTree := (.conflictDup 3 5 8 11)
theorem t153276_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,7,5,11,6,2] [] [] t153276 = true := by
  decide +kernel
def t153275 : CertTree := (.advance 6 8 t183281)
theorem t153275_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,7,5,0,6,2] [] [] t153275 = true := by
  dsimp only [t153275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183281_ok]
  decide +kernel
def t153274 : CertTree := (.conflictDup 1 3 6 8)
theorem t153274_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,7,5,0,6,2] [] [] t153274 = true := by
  decide +kernel
def t153273 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153273_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,7,5,0,6,2] [11] [] t153273 = true := by
  decide +kernel
def t114500 : CertTree := (.conflictDup 6 8 8 11)
theorem t114500_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,7,10,9,6,2] [] [] t114500 = true := by
  decide +kernel
def t114499 : CertTree := (.conflictDup 5 7 8 11)
theorem t114499_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,7,0,9,6,2] [] [] t114499 = true := by
  decide +kernel
def t114498 : CertTree := (.branch false t154374 [(2,t154375),(5,t154376),(7,t154377)])
theorem t114498_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,7,0,9,6,2] [] [] t114498 = true := by
  dsimp only [t114498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154374_ok,t154375_ok,t154376_ok,t154377_ok]
  decide +kernel
def t114497 : CertTree := (.conflictDup 0 3 8 10)
theorem t114497_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,7,0,9,6,2] [] [] t114497 = true := by
  decide +kernel
def t114496 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114496_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,7,0,9,6,2] [10] [] t114496 = true := by
  decide +kernel
def t114495 : CertTree := (.conflictDup 6 8 8 10)
theorem t114495_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,7,9,10,6,2] [] [] t114495 = true := by
  decide +kernel
def t114494 : CertTree := (.branch false t154370 [(2,t154371),(4,t154372),(8,t154373)])
theorem t114494_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,7,9,0,6,2] [] [] t114494 = true := by
  dsimp only [t114494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154370_ok,t154371_ok,t154372_ok,t154373_ok]
  decide +kernel
def t114493 : CertTree := (.branch false t154366 [(2,t154367),(5,t154368),(8,t154369)])
theorem t114493_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,7,9,0,6,2] [] [] t114493 = true := by
  dsimp only [t114493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154366_ok,t154367_ok,t154368_ok,t154369_ok]
  decide +kernel
def t114492 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t114492_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,7,9,0,6,2] [] [] t114492 = true := by
  decide +kernel
def t114491 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114491_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,7,9,0,6,2] [10] [] t114491 = true := by
  decide +kernel
def t114490 : CertTree := (.conflictDup 5 7 8 10)
theorem t114490_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,7,0,10,6,2] [] [] t114490 = true := by
  decide +kernel
def t114489 : CertTree := (.branch false t154362 [(2,t154363),(4,t154364),(8,t154365)])
theorem t114489_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,7,10,0,6,2] [] [] t114489 = true := by
  dsimp only [t114489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154362_ok,t154363_ok,t154364_ok,t154365_ok]
  decide +kernel
def t114488 : CertTree := (.branch false t154358 [(2,t154359),(7,t154360),(8,t154361)])
theorem t114488_ok : checkTreeNode 12 85 11 [4,1,0,3,10,9,7,0,0,6,2] [] [] t114488 = true := by
  dsimp only [t114488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154358_ok,t154359_ok,t154360_ok,t154361_ok]
  decide +kernel
def t114487 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t114487_ok : checkTreeNode 12 85 11 [4,1,10,3,0,9,7,0,0,6,2] [] [] t114487 = true := by
  decide +kernel
def t114486 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114486_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,7,0,0,6,2] [10] [] t114486 = true := by
  decide +kernel
def t114485 : CertTree := (.branch false t154354 [(2,t154355),(5,t154356),(7,t154357)])
theorem t114485_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,7,0,10,6,2] [] [] t114485 = true := by
  dsimp only [t114485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154354_ok,t154355_ok,t154356_ok,t154357_ok]
  decide +kernel
def t114484 : CertTree := (.branch false t154350 [(2,t154351),(5,t154352),(8,t154353)])
theorem t114484_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,7,10,0,6,2] [] [] t114484 = true := by
  dsimp only [t114484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154350_ok,t154351_ok,t154352_ok,t154353_ok]
  decide +kernel
def t114483 : CertTree := (.branch false t154346 [(2,t154347),(7,t154348),(8,t154349)])
theorem t114483_ok : checkTreeNode 12 85 11 [4,1,0,3,9,10,7,0,0,6,2] [] [] t114483 = true := by
  dsimp only [t114483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154346_ok,t154347_ok,t154348_ok,t154349_ok]
  decide +kernel
def t114482 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t114482_ok : checkTreeNode 12 85 11 [4,1,10,3,9,0,7,0,0,6,2] [] [] t114482 = true := by
  decide +kernel
def t114481 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114481_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,7,0,0,6,2] [10] [] t114481 = true := by
  decide +kernel
def t114480 : CertTree := (.branch false t154342 [(2,t154343),(4,t154344),(6,t154345)])
theorem t114480_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,10,9,6,2] [] [] t114480 = true := by
  dsimp only [t114480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154342_ok,t154343_ok,t154344_ok,t154345_ok]
  decide +kernel
def t114479 : CertTree := (.conflictDup 5 7 8 11)
theorem t114479_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,10,0,9,6,2] [] [] t114479 = true := by
  decide +kernel
def t114478 : CertTree := (.conflictDup 4 6 8 11)
theorem t114478_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,0,0,9,6,2] [] [] t114478 = true := by
  decide +kernel
def t114477 : CertTree := (.conflictDup 0 3 8 10)
theorem t114477_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,0,0,9,6,2] [] [] t114477 = true := by
  decide +kernel
def t114476 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114476_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,0,9,6,2] [10] [] t114476 = true := by
  decide +kernel
def t114475 : CertTree := (.branch false t154338 [(2,t154339),(4,t154340),(6,t154341)])
theorem t114475_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,9,10,6,2] [] [] t114475 = true := by
  dsimp only [t114475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154338_ok,t154339_ok,t154340_ok,t154341_ok]
  decide +kernel
def t114474 : CertTree := (.branch false t154334 [(2,t154335),(4,t154336),(8,t154337)])
theorem t114474_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,10,9,0,6,2] [] [] t114474 = true := by
  dsimp only [t114474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154334_ok,t154335_ok,t154336_ok,t154337_ok]
  decide +kernel
def t114473 : CertTree := (.branch false t154330 [(2,t154331),(6,t154332),(8,t154333)])
theorem t114473_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,0,9,0,6,2] [] [] t114473 = true := by
  dsimp only [t114473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154330_ok,t154331_ok,t154332_ok,t154333_ok]
  decide +kernel
def t114472 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t114472_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,0,9,0,6,2] [] [] t114472 = true := by
  decide +kernel
def t114471 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114471_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,9,0,6,2] [10] [] t114471 = true := by
  decide +kernel
def t114470 : CertTree := (.conflictDup 5 7 8 10)
theorem t114470_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,9,0,10,6,2] [] [] t114470 = true := by
  decide +kernel
def t114469 : CertTree := (.branch false t154326 [(2,t154327),(4,t154328),(8,t154329)])
theorem t114469_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,9,10,0,6,2] [] [] t114469 = true := by
  dsimp only [t114469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154326_ok,t154327_ok,t154328_ok,t154329_ok]
  decide +kernel
def t114468 : CertTree := (.branch false t154322 [(2,t154323),(7,t154324),(8,t154325)])
theorem t114468_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,9,0,0,6,2] [] [] t114468 = true := by
  dsimp only [t114468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154322_ok,t154323_ok,t154324_ok,t154325_ok]
  decide +kernel
def t114467 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t114467_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,9,0,0,6,2] [] [] t114467 = true := by
  decide +kernel
def t114466 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114466_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,9,0,0,6,2] [10] [] t114466 = true := by
  decide +kernel
def t114465 : CertTree := (.conflictDup 4 6 8 10)
theorem t114465_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,0,0,10,6,2] [] [] t114465 = true := by
  decide +kernel
def t114464 : CertTree := (.branch false t154318 [(2,t154319),(6,t154320),(8,t154321)])
theorem t114464_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,0,10,0,6,2] [] [] t114464 = true := by
  dsimp only [t114464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154318_ok,t154319_ok,t154320_ok,t154321_ok]
  decide +kernel
def t114463 : CertTree := (.branch false t154314 [(2,t154315),(7,t154316),(8,t154317)])
theorem t114463_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,10,0,0,6,2] [] [] t114463 = true := by
  dsimp only [t114463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154314_ok,t154315_ok,t154316_ok,t154317_ok]
  decide +kernel
def t114462 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t114462_ok : checkTreeNode 12 85 11 [4,1,10,3,9,7,0,0,0,6,2] [] [] t114462 = true := by
  decide +kernel
def t114461 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t114461_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,0,0,0,6,2] [10] [] t114461 = true := by
  decide +kernel
def t113617 : CertTree := (.conflictDup 5 7 8 10)
theorem t113617_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,7,5,10,6,2] [] [] t113617 = true := by
  decide +kernel
def t113616 : CertTree := (.branch false t153293 [(2,t153294),(3,t153295),(8,t153296)])
theorem t113616_ok : checkTreeNode 12 85 11 [3,1,0,0,10,9,7,5,0,6,2] [] [] t113616 = true := by
  dsimp only [t113616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153293_ok,t153294_ok,t153295_ok,t153296_ok]
  decide +kernel
def t113615 : CertTree := (.branch false t153289 [(2,t153290),(4,t153291),(8,t153292)])
theorem t113615_ok : checkTreeNode 12 85 11 [3,1,0,10,0,9,7,5,0,6,2] [] [] t113615 = true := by
  dsimp only [t113615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153289_ok,t153290_ok,t153291_ok,t153292_ok]
  decide +kernel
def t113614 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t113614_ok : checkTreeNode 12 85 11 [3,1,10,0,0,9,7,5,0,6,2] [] [] t113614 = true := by
  decide +kernel
def t113613 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113613_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,7,5,0,6,2] [10] [] t113613 = true := by
  decide +kernel
def t113612 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t113612_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,7,5,10,6,2] [] [] t113612 = true := by
  decide +kernel
def t113611 : CertTree := (.branch false t153285 [(2,t153286),(3,t153287),(8,t153288)])
theorem t113611_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,7,5,0,6,2] [] [] t113611 = true := by
  dsimp only [t113611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153285_ok,t153286_ok,t153287_ok,t153288_ok]
  decide +kernel
def t113610 : CertTree := (.branch false t153281 [(2,t153282),(5,t153283),(8,t153284)])
theorem t113610_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,7,5,0,6,2] [] [] t113610 = true := by
  dsimp only [t113610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153281_ok,t153282_ok,t153283_ok,t153284_ok]
  decide +kernel
def t113609 : CertTree := (.dual 10000 [(3333,p 0xa9294063182108),(6667,p 0x63182108)] [])
theorem t113609_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,7,5,0,6,2] [] [] t113609 = true := by
  decide +kernel
def t113608 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113608_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,7,5,0,6,2] [10] [] t113608 = true := by
  decide +kernel
def t113607 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t113607_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,7,5,10,6,2] [] [] t113607 = true := by
  decide +kernel
def t113606 : CertTree := (.branch false t153277 [(2,t153278),(4,t153279),(8,t153280)])
theorem t113606_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,7,5,0,6,2] [] [] t113606 = true := by
  dsimp only [t113606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153277_ok,t153278_ok,t153279_ok,t153280_ok]
  decide +kernel
def t113605 : CertTree := (.branch false t153273 [(2,t153274),(5,t153275),(8,t153276)])
theorem t113605_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,7,5,0,6,2] [] [] t113605 = true := by
  dsimp only [t113605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153273_ok,t153274_ok,t153275_ok,t153276_ok]
  decide +kernel
def t113604 : CertTree := (.dual 5 [(1,p 0x5ca4a07962948),(3,p 0x1a294a)] [])
theorem t113604_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,7,5,0,6,2] [] [] t113604 = true := by
  decide +kernel
def t113603 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113603_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,7,5,0,6,2] [10] [] t113603 = true := by
  decide +kernel
def t75354 : CertTree := (.branch false t114496 [(2,t114497),(4,t114498),(5,t114499),(7,t114500)])
theorem t75354_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,7,0,9,6,2] [] [] t75354 = true := by
  dsimp only [t75354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114496_ok,t114497_ok,t114498_ok,t114499_ok,t114500_ok]
  decide +kernel
def t75353 : CertTree := (.branch false t114491 [(2,t114492),(4,t114493),(5,t114494),(8,t114495)])
theorem t75353_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,7,9,0,6,2] [] [] t75353 = true := by
  dsimp only [t75353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114491_ok,t114492_ok,t114493_ok,t114494_ok,t114495_ok]
  decide +kernel
def t75352 : CertTree := (.branch false t114486 [(2,t114487),(4,t114488),(7,t114489),(8,t114490)])
theorem t75352_ok : checkTreeNode 12 85 10 [4,1,0,3,0,9,7,0,0,6,2] [] [] t75352 = true := by
  dsimp only [t75352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114486_ok,t114487_ok,t114488_ok,t114489_ok,t114490_ok]
  decide +kernel
def t75351 : CertTree := (.branch false t114481 [(2,t114482),(5,t114483),(7,t114484),(8,t114485)])
theorem t75351_ok : checkTreeNode 12 85 10 [4,1,0,3,9,0,7,0,0,6,2] [] [] t75351 = true := by
  dsimp only [t75351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114481_ok,t114482_ok,t114483_ok,t114484_ok,t114485_ok]
  decide +kernel
def t75350 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t75350_ok : checkTreeNode 12 85 10 [4,1,9,3,0,0,7,0,0,6,2] [] [] t75350 = true := by
  decide +kernel
def t75349 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75349_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,7,0,0,6,2] [9] [] t75349 = true := by
  decide +kernel
def t75348 : CertTree := (.branch false t114476 [(2,t114477),(4,t114478),(6,t114479),(7,t114480)])
theorem t75348_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,0,9,6,2] [] [] t75348 = true := by
  dsimp only [t75348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114476_ok,t114477_ok,t114478_ok,t114479_ok,t114480_ok]
  decide +kernel
def t75347 : CertTree := (.branch false t114471 [(2,t114472),(4,t114473),(6,t114474),(8,t114475)])
theorem t75347_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,9,0,6,2] [] [] t75347 = true := by
  dsimp only [t75347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114471_ok,t114472_ok,t114473_ok,t114474_ok,t114475_ok]
  decide +kernel
def t75346 : CertTree := (.branch false t114466 [(2,t114467),(4,t114468),(7,t114469),(8,t114470)])
theorem t75346_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,9,0,0,6,2] [] [] t75346 = true := by
  dsimp only [t75346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114466_ok,t114467_ok,t114468_ok,t114469_ok,t114470_ok]
  decide +kernel
def t75345 : CertTree := (.branch false t114461 [(2,t114462),(6,t114463),(7,t114464),(8,t114465)])
theorem t75345_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,0,0,0,6,2] [] [] t75345 = true := by
  dsimp only [t75345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114461_ok,t114462_ok,t114463_ok,t114464_ok,t114465_ok]
  decide +kernel
def t75344 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t75344_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,0,0,0,6,2] [] [] t75344 = true := by
  decide +kernel
def t75343 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75343_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,0,0,6,2] [9] [] t75343 = true := by
  decide +kernel
def t74776 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t74776_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,7,5,9,6,2] [] [] t74776 = true := by
  decide +kernel
def t74775 : CertTree := (.branch false t113613 [(2,t113614),(3,t113615),(4,t113616),(8,t113617)])
theorem t74775_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,7,5,0,6,2] [] [] t74775 = true := by
  dsimp only [t74775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113613_ok,t113614_ok,t113615_ok,t113616_ok,t113617_ok]
  decide +kernel
def t74774 : CertTree := (.branch false t113608 [(2,t113609),(3,t113610),(5,t113611),(8,t113612)])
theorem t74774_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,7,5,0,6,2] [] [] t74774 = true := by
  dsimp only [t74774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113608_ok,t113609_ok,t113610_ok,t113611_ok,t113612_ok]
  decide +kernel
def t74773 : CertTree := (.branch false t113603 [(2,t113604),(4,t113605),(5,t113606),(8,t113607)])
theorem t74773_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,7,5,0,6,2] [] [] t74773 = true := by
  dsimp only [t74773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113603_ok,t113604_ok,t113605_ok,t113606_ok,t113607_ok]
  decide +kernel
def t74772 : CertTree := (.dual 2 [(1,p 0xa4a46962108),(1,p 0x6962108)] [])
theorem t74772_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,7,5,0,6,2] [] [] t74772 = true := by
  decide +kernel
def t74771 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t74771_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,7,5,0,6,2] [9] [] t74771 = true := by
  decide +kernel
def t40503 : CertTree := (.branch false t75349 [(2,t75350),(4,t75351),(5,t75352),(7,t75353),(8,t75354)])
theorem t40503_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,7,0,0,6,2] [] [] t40503 = true := by
  dsimp only [t40503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75349_ok,t75350_ok,t75351_ok,t75352_ok,t75353_ok,t75354_ok]
  decide +kernel
def t40502 : CertTree := (.branch false t75343 [(2,t75344),(4,t75345),(6,t75346),(7,t75347),(8,t75348)])
theorem t40502_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,0,0,0,6,2] [] [] t40502 = true := by
  dsimp only [t40502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75343_ok,t75344_ok,t75345_ok,t75346_ok,t75347_ok,t75348_ok]
  decide +kernel
def t40238 : CertTree := (.branch false t74771 [(2,t74772),(3,t74773),(4,t74774),(5,t74775),(8,t74776)])
theorem t40238_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,7,5,0,6,2] [] [] t40238 = true := by
  dsimp only [t40238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74771_ok,t74772_ok,t74773_ok,t74774_ok,t74775_ok,t74776_ok]
  decide +kernel
def t19898 : CertTree := (.advance 9 11 t40503)
theorem t19898_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,7,0,0,6,2] [] [] t19898 = true := by
  dsimp only [t19898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40503_ok]
  decide +kernel
def t19897 : CertTree := (.advance 9 11 t40502)
theorem t19897_ok : checkTreeNode 12 85 8 [4,1,0,3,0,7,0,0,0,6,2] [] [] t19897 = true := by
  dsimp only [t19897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40502_ok]
  decide +kernel
def t19896 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(2,p 0x2689e318c)] [])
theorem t19896_ok : checkTreeNode 12 85 8 [4,1,0,3,7,0,0,0,0,6,2] [] [] t19896 = true := by
  decide +kernel
def t19895 : CertTree := (.conflictDup 1 3 9 11)
theorem t19895_ok : checkTreeNode 12 85 8 [4,1,7,3,0,0,0,0,0,6,2] [] [] t19895 = true := by
  decide +kernel
def t19894 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t19894_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,0,0,6,2] [7] [] t19894 = true := by
  decide +kernel
def t19818 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19818_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,5,7,6,2] [] [] t19818 = true := by
  decide +kernel
def t19817 : CertTree := (.advance 9 11 t40238)
theorem t19817_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,7,5,0,6,2] [] [] t19817 = true := by
  dsimp only [t19817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40238_ok]
  decide +kernel
end Pure12L85
