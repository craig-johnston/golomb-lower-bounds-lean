import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207264 : CertTree := (.conflictDup 4 7 8 11)
theorem t207264_ok : checkTreeNode 12 85 15 [3,1,11,0,5,8,10,6,14,7,2] [] [] t207264 = true := by
  decide +kernel
def t207263 : CertTree := (.conflictDup 0 4 4 8)
theorem t207263_ok : checkTreeNode 12 85 15 [3,1,11,14,5,8,10,6,0,7,2] [] [] t207263 = true := by
  decide +kernel
def t207262 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207262_ok : checkTreeNode 12 85 15 [3,1,11,0,5,8,10,6,0,7,2] [14] [] t207262 = true := by
  decide +kernel
def t207261 : CertTree := (.conflictDup 5 7 8 11)
theorem t207261_ok : checkTreeNode 12 85 15 [3,1,0,8,5,7,14,6,10,9,2] [] [] t207261 = true := by
  decide +kernel
def t207260 : CertTree := (.conflictDup 2 5 7 11)
theorem t207260_ok : checkTreeNode 12 85 15 [3,1,14,8,5,7,0,6,10,9,2] [] [] t207260 = true := by
  decide +kernel
def t207259 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207259_ok : checkTreeNode 12 85 15 [3,1,0,8,5,7,0,6,10,9,2] [14] [] t207259 = true := by
  decide +kernel
def t207258 : CertTree := (.conflictDup 4 7 7 11)
theorem t207258_ok : checkTreeNode 12 85 15 [3,1,0,7,5,8,14,6,10,9,2] [] [] t207258 = true := by
  decide +kernel
def t207257 : CertTree := (.conflictDup 2 4 8 11)
theorem t207257_ok : checkTreeNode 12 85 15 [3,1,14,7,5,8,0,6,10,9,2] [] [] t207257 = true := by
  decide +kernel
def t207256 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207256_ok : checkTreeNode 12 85 15 [3,1,0,7,5,8,0,6,10,9,2] [14] [] t207256 = true := by
  decide +kernel
def t199652 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t199652_ok : checkTreeNode 12 85 14 [3,1,11,0,5,13,8,6,10,7,2] [] [] t199652 = true := by
  decide +kernel
def t199651 : CertTree := (.conflictDup 1 4 7 11)
theorem t199651_ok : checkTreeNode 12 85 14 [3,1,11,13,5,0,8,6,10,7,2] [] [] t199651 = true := by
  decide +kernel
def t199650 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199650_ok : checkTreeNode 12 85 14 [3,1,11,0,5,0,8,6,10,7,2] [13] [] t199650 = true := by
  decide +kernel
def t199649 : CertTree := (.branch false t207262 [(3,t207263),(8,t207264)])
theorem t199649_ok : checkTreeNode 12 85 14 [3,1,11,0,5,8,10,6,0,7,2] [] [] t199649 = true := by
  dsimp only [t199649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207262_ok,t207263_ok,t207264_ok]
  decide +kernel
def t199648 : CertTree := (.conflictDup 4 7 8 11)
theorem t199648_ok : checkTreeNode 12 85 14 [3,1,0,9,5,7,11,6,13,8,2] [] [] t199648 = true := by
  decide +kernel
def t199647 : CertTree := (.conflictDup 0 3 6 8)
theorem t199647_ok : checkTreeNode 12 85 14 [3,1,13,9,5,7,11,6,0,8,2] [] [] t199647 = true := by
  decide +kernel
def t199646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199646_ok : checkTreeNode 12 85 14 [3,1,0,9,5,7,11,6,0,8,2] [13] [] t199646 = true := by
  decide +kernel
def t199645 : CertTree := (.conflictDup 6 8 8 11)
theorem t199645_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,13,6,8,9,2] [] [] t199645 = true := by
  decide +kernel
def t199644 : CertTree := (.conflictDup 0 3 8 10)
theorem t199644_ok : checkTreeNode 12 85 14 [3,1,13,10,5,7,0,6,8,9,2] [] [] t199644 = true := by
  decide +kernel
def t199643 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199643_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,0,6,8,9,2] [13] [] t199643 = true := by
  decide +kernel
def t199642 : CertTree := (.branch false t207259 [(2,t207260),(6,t207261)])
theorem t199642_ok : checkTreeNode 12 85 14 [3,1,0,8,5,7,0,6,10,9,2] [] [] t199642 = true := by
  dsimp only [t199642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207259_ok,t207260_ok,t207261_ok]
  decide +kernel
def t199641 : CertTree := (.conflictDup 4 7 7 11)
theorem t199641_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,9,6,11,8,2] [] [] t199641 = true := by
  decide +kernel
def t199640 : CertTree := (.conflictDup 1 4 8 11)
theorem t199640_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,9,6,11,8,2] [] [] t199640 = true := by
  decide +kernel
def t199639 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199639_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,9,6,11,8,2] [13] [] t199639 = true := by
  decide +kernel
def t199638 : CertTree := (.conflictDup 3 6 8 11)
theorem t199638_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,9,6,13,8,2] [] [] t199638 = true := by
  decide +kernel
def t199637 : CertTree := (.conflictDup 1 5 5 8)
theorem t199637_ok : checkTreeNode 12 85 14 [3,1,13,7,5,11,9,6,0,8,2] [] [] t199637 = true := by
  decide +kernel
def t199636 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199636_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,9,6,0,8,2] [13] [] t199636 = true := by
  decide +kernel
def t199635 : CertTree := (.conflictDup 3 6 8 10)
theorem t199635_ok : checkTreeNode 12 85 14 [3,1,0,7,5,9,11,6,13,8,2] [] [] t199635 = true := by
  decide +kernel
def t199634 : CertTree := (.conflictDup 0 3 6 8)
theorem t199634_ok : checkTreeNode 12 85 14 [3,1,13,7,5,9,11,6,0,8,2] [] [] t199634 = true := by
  decide +kernel
def t199633 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199633_ok : checkTreeNode 12 85 14 [3,1,0,7,5,9,11,6,0,8,2] [13] [] t199633 = true := by
  decide +kernel
def t199632 : CertTree := (.conflictDup 6 8 8 11)
theorem t199632_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,13,6,8,9,2] [] [] t199632 = true := by
  decide +kernel
def t199631 : CertTree := (.conflictDup 0 3 8 10)
theorem t199631_ok : checkTreeNode 12 85 14 [3,1,13,7,5,10,0,6,8,9,2] [] [] t199631 = true := by
  decide +kernel
def t199630 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199630_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,0,6,8,9,2] [13] [] t199630 = true := by
  decide +kernel
def t199629 : CertTree := (.branch false t207256 [(2,t207257),(6,t207258)])
theorem t199629_ok : checkTreeNode 12 85 14 [3,1,0,7,5,8,0,6,10,9,2] [] [] t199629 = true := by
  dsimp only [t199629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207256_ok,t207257_ok,t207258_ok]
  decide +kernel
def t182376 : CertTree := (.branch false t199650 [(3,t199651),(5,t199652)])
theorem t182376_ok : checkTreeNode 12 85 13 [3,1,11,0,5,0,8,6,10,7,2] [] [] t182376 = true := by
  dsimp only [t182376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199650_ok,t199651_ok,t199652_ok]
  decide +kernel
def t182375 : CertTree := (.conflictDup 5 7 7 9)
theorem t182375_ok : checkTreeNode 12 85 13 [3,1,0,11,5,10,8,6,12,7,2] [] [] t182375 = true := by
  decide +kernel
def t182374 : CertTree := (.conflictDup 1 4 5 8)
theorem t182374_ok : checkTreeNode 12 85 13 [3,1,12,11,5,10,8,6,0,7,2] [] [] t182374 = true := by
  decide +kernel
def t182373 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182373_ok : checkTreeNode 12 85 13 [3,1,0,11,5,10,8,6,0,7,2] [12] [] t182373 = true := by
  decide +kernel
def t182372 : CertTree := (.conflictDup 5 7 8 11)
theorem t182372_ok : checkTreeNode 12 85 13 [3,1,0,10,5,12,8,6,11,7,2] [] [] t182372 = true := by
  decide +kernel
def t182371 : CertTree := (.conflictDup 0 4 7 11)
theorem t182371_ok : checkTreeNode 12 85 13 [3,1,12,10,5,0,8,6,11,7,2] [] [] t182371 = true := by
  decide +kernel
def t182370 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182370_ok : checkTreeNode 12 85 13 [3,1,0,10,5,0,8,6,11,7,2] [12] [] t182370 = true := by
  decide +kernel
def t182369 : CertTree := (.conflictDup 5 7 8 10)
theorem t182369_ok : checkTreeNode 12 85 13 [3,1,0,10,5,11,8,6,12,7,2] [] [] t182369 = true := by
  decide +kernel
def t182368 : CertTree := (.conflictDup 0 3 4 6)
theorem t182368_ok : checkTreeNode 12 85 13 [3,1,12,10,5,11,8,6,0,7,2] [] [] t182368 = true := by
  decide +kernel
def t182367 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182367_ok : checkTreeNode 12 85 13 [3,1,0,10,5,11,8,6,0,7,2] [12] [] t182367 = true := by
  decide +kernel
def t182366 : CertTree := (.advance 4 6 t199649)
theorem t182366_ok : checkTreeNode 12 85 13 [3,1,11,0,5,8,10,6,0,7,2] [] [] t182366 = true := by
  dsimp only [t182366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199649_ok]
  decide +kernel
def t182365 : CertTree := (.conflictDup 5 7 8 11)
theorem t182365_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,12,6,11,7,2] [] [] t182365 = true := by
  decide +kernel
def t182364 : CertTree := (.conflictDup 0 4 7 11)
theorem t182364_ok : checkTreeNode 12 85 13 [3,1,12,10,5,8,0,6,11,7,2] [] [] t182364 = true := by
  decide +kernel
def t182363 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182363_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,0,6,11,7,2] [12] [] t182363 = true := by
  decide +kernel
def t182362 : CertTree := (.conflictDup 5 7 8 10)
theorem t182362_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,11,6,12,7,2] [] [] t182362 = true := by
  decide +kernel
def t182361 : CertTree := (.conflictDup 1 3 4 6)
theorem t182361_ok : checkTreeNode 12 85 13 [3,1,12,10,5,8,11,6,0,7,2] [] [] t182361 = true := by
  decide +kernel
def t182360 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182360_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,11,6,0,7,2] [12] [] t182360 = true := by
  decide +kernel
def t182359 : CertTree := (.conflictDup 4 6 7 9)
theorem t182359_ok : checkTreeNode 12 85 13 [3,1,0,8,5,12,10,6,11,7,2] [] [] t182359 = true := by
  decide +kernel
def t182358 : CertTree := (.conflictDup 2 4 8 11)
theorem t182358_ok : checkTreeNode 12 85 13 [3,1,12,8,5,0,10,6,11,7,2] [] [] t182358 = true := by
  decide +kernel
def t182357 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182357_ok : checkTreeNode 12 85 13 [3,1,0,8,5,0,10,6,11,7,2] [12] [] t182357 = true := by
  decide +kernel
def t182356 : CertTree := (.conflictDup 6 8 8 10)
theorem t182356_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,12,6,11,7,2] [] [] t182356 = true := by
  decide +kernel
def t182355 : CertTree := (.conflictDup 2 4 8 11)
theorem t182355_ok : checkTreeNode 12 85 13 [3,1,12,8,5,10,0,6,11,7,2] [] [] t182355 = true := by
  decide +kernel
def t182354 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182354_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,0,6,11,7,2] [12] [] t182354 = true := by
  decide +kernel
def t182353 : CertTree := (.conflictDup 5 7 8 11)
theorem t182353_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,11,6,12,7,2] [] [] t182353 = true := by
  decide +kernel
def t182352 : CertTree := (.conflictDup 1 4 5 7)
theorem t182352_ok : checkTreeNode 12 85 13 [3,1,12,8,5,10,11,6,0,7,2] [] [] t182352 = true := by
  decide +kernel
def t182351 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182351_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,11,6,0,7,2] [12] [] t182351 = true := by
  decide +kernel
def t182350 : CertTree := (.conflictDup 5 7 7 10)
theorem t182350_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,12,6,7,8,2] [] [] t182350 = true := by
  decide +kernel
def t182349 : CertTree := (.conflictDup 2 4 7 11)
theorem t182349_ok : checkTreeNode 12 85 13 [3,1,12,11,5,9,0,6,7,8,2] [] [] t182349 = true := by
  decide +kernel
def t182348 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182348_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,0,6,7,8,2] [12] [] t182348 = true := by
  decide +kernel
def t182347 : CertTree := (.conflictDup 5 7 7 11)
theorem t182347_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,12,6,7,8,2] [] [] t182347 = true := by
  decide +kernel
def t182346 : CertTree := (.conflictDup 2 4 7 10)
theorem t182346_ok : checkTreeNode 12 85 13 [3,1,12,9,5,11,0,6,7,8,2] [] [] t182346 = true := by
  decide +kernel
def t182345 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182345_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,0,6,7,8,2] [12] [] t182345 = true := by
  decide +kernel
def t182344 : CertTree := (.conflictDup 5 7 7 9)
theorem t182344_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,7,6,12,8,2] [] [] t182344 = true := by
  decide +kernel
def t182343 : CertTree := (.conflictDup 1 3 6 8)
theorem t182343_ok : checkTreeNode 12 85 13 [3,1,12,9,5,11,7,6,0,8,2] [] [] t182343 = true := by
  decide +kernel
def t182342 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182342_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,7,6,0,8,2] [12] [] t182342 = true := by
  decide +kernel
def t182341 : CertTree := (.branch false t199646 [(2,t199647),(8,t199648)])
theorem t182341_ok : checkTreeNode 12 85 13 [3,1,0,9,5,7,11,6,0,8,2] [] [] t182341 = true := by
  dsimp only [t182341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199646_ok,t199647_ok,t199648_ok]
  decide +kernel
def t182340 : CertTree := (.branch false t199643 [(2,t199644),(6,t199645)])
theorem t182340_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,0,6,8,9,2] [] [] t182340 = true := by
  dsimp only [t182340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199643_ok,t199644_ok,t199645_ok]
  decide +kernel
def t182339 : CertTree := (.advance 3 5 t199642)
theorem t182339_ok : checkTreeNode 12 85 13 [3,1,0,8,5,7,0,6,10,9,2] [] [] t182339 = true := by
  dsimp only [t182339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199642_ok]
  decide +kernel
def t182338 : CertTree := (.branch false t199639 [(2,t199640),(5,t199641)])
theorem t182338_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,9,6,11,8,2] [] [] t182338 = true := by
  dsimp only [t182338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199639_ok,t199640_ok,t199641_ok]
  decide +kernel
def t182337 : CertTree := (.branch false t199636 [(2,t199637),(8,t199638)])
theorem t182337_ok : checkTreeNode 12 85 13 [3,1,0,7,5,11,9,6,0,8,2] [] [] t182337 = true := by
  dsimp only [t182337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199636_ok,t199637_ok,t199638_ok]
  decide +kernel
def t182336 : CertTree := (.branch false t199633 [(2,t199634),(8,t199635)])
theorem t182336_ok : checkTreeNode 12 85 13 [3,1,0,7,5,9,11,6,0,8,2] [] [] t182336 = true := by
  dsimp only [t182336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199633_ok,t199634_ok,t199635_ok]
  decide +kernel
def t182335 : CertTree := (.branch false t199630 [(2,t199631),(6,t199632)])
theorem t182335_ok : checkTreeNode 12 85 13 [3,1,0,7,5,10,0,6,8,9,2] [] [] t182335 = true := by
  dsimp only [t182335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199630_ok,t199631_ok,t199632_ok]
  decide +kernel
def t182334 : CertTree := (.advance 4 6 t199629)
theorem t182334_ok : checkTreeNode 12 85 13 [3,1,0,7,5,8,0,6,10,9,2] [] [] t182334 = true := by
  dsimp only [t182334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199629_ok]
  decide +kernel
def t151992 : CertTree := (.conflictDup 5 7 7 10)
theorem t151992_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,10,6,8,7,2] [] [] t151992 = true := by
  decide +kernel
def t151991 : CertTree := (.conflictDup 3 5 6 8)
theorem t151991_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,10,6,8,7,2] [] [] t151991 = true := by
  decide +kernel
def t151990 : CertTree := (.conflictDup 0 3 8 10)
theorem t151990_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,10,6,8,7,2] [] [] t151990 = true := by
  decide +kernel
def t151989 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151989_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,10,6,8,7,2] [11] [] t151989 = true := by
  decide +kernel
def t151988 : CertTree := (.conflictDup 5 7 8 11)
theorem t151988_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,8,6,10,7,2] [] [] t151988 = true := by
  decide +kernel
def t151987 : CertTree := (.conflictDup 3 5 7 9)
theorem t151987_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,8,6,10,7,2] [] [] t151987 = true := by
  decide +kernel
def t151986 : CertTree := (.advance 1 3 t182376)
theorem t151986_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,8,6,10,7,2] [] [] t151986 = true := by
  dsimp only [t151986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182376_ok]
  decide +kernel
def t151985 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151985_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,8,6,10,7,2] [11] [] t151985 = true := by
  decide +kernel
def t151984 : CertTree := (.conflictDup 5 7 8 10)
theorem t151984_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,8,6,11,7,2] [] [] t151984 = true := by
  decide +kernel
def t151983 : CertTree := (.branch false t182373 [(2,t182374),(8,t182375)])
theorem t151983_ok : checkTreeNode 12 85 12 [3,1,0,11,5,10,8,6,0,7,2] [] [] t151983 = true := by
  dsimp only [t151983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182373_ok,t182374_ok,t182375_ok]
  decide +kernel
def t151982 : CertTree := (.conflictDup 0 3 4 6)
theorem t151982_ok : checkTreeNode 12 85 12 [3,1,11,0,5,10,8,6,0,7,2] [] [] t151982 = true := by
  decide +kernel
def t151981 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151981_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,8,6,0,7,2] [11] [] t151981 = true := by
  decide +kernel
def t151980 : CertTree := (.branch false t182370 [(2,t182371),(5,t182372)])
theorem t151980_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,8,6,11,7,2] [] [] t151980 = true := by
  dsimp only [t151980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182370_ok,t182371_ok,t182372_ok]
  decide +kernel
def t151979 : CertTree := (.branch false t182367 [(2,t182368),(8,t182369)])
theorem t151979_ok : checkTreeNode 12 85 12 [3,1,0,10,5,11,8,6,0,7,2] [] [] t151979 = true := by
  dsimp only [t151979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182367_ok,t182368_ok,t182369_ok]
  decide +kernel
def t151978 : CertTree := (.conflictDup 0 3 3 5)
theorem t151978_ok : checkTreeNode 12 85 12 [3,1,11,10,5,0,8,6,0,7,2] [] [] t151978 = true := by
  decide +kernel
def t151977 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151977_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,8,6,0,7,2] [11] [] t151977 = true := by
  decide +kernel
def t151976 : CertTree := (.conflictDup 5 7 8 11)
theorem t151976_ok : checkTreeNode 12 85 12 [3,1,0,0,5,8,11,6,10,7,2] [] [] t151976 = true := by
  decide +kernel
def t151975 : CertTree := (.conflictDup 3 5 7 9)
theorem t151975_ok : checkTreeNode 12 85 12 [3,1,0,11,5,8,0,6,10,7,2] [] [] t151975 = true := by
  decide +kernel
def t151974 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t151974_ok : checkTreeNode 12 85 12 [3,1,11,0,5,8,0,6,10,7,2] [] [] t151974 = true := by
  decide +kernel
def t151973 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t151973_ok : checkTreeNode 12 85 12 [3,1,0,0,5,8,0,6,10,7,2] [11] [] t151973 = true := by
  decide +kernel
def t151972 : CertTree := (.conflictDup 5 7 8 10)
theorem t151972_ok : checkTreeNode 12 85 12 [3,1,0,0,5,8,10,6,11,7,2] [] [] t151972 = true := by
  decide +kernel
def t151971 : CertTree := (.conflictDup 3 5 6 8)
theorem t151971_ok : checkTreeNode 12 85 12 [3,1,0,11,5,8,10,6,0,7,2] [] [] t151971 = true := by
  decide +kernel
def t151970 : CertTree := (.advance 1 3 t182366)
theorem t151970_ok : checkTreeNode 12 85 12 [3,1,11,0,5,8,10,6,0,7,2] [] [] t151970 = true := by
  dsimp only [t151970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182366_ok]
  decide +kernel
def t151969 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151969_ok : checkTreeNode 12 85 12 [3,1,0,0,5,8,10,6,0,7,2] [11] [] t151969 = true := by
  decide +kernel
def t151968 : CertTree := (.branch false t182363 [(2,t182364),(6,t182365)])
theorem t151968_ok : checkTreeNode 12 85 12 [3,1,0,10,5,8,0,6,11,7,2] [] [] t151968 = true := by
  dsimp only [t151968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182363_ok,t182364_ok,t182365_ok]
  decide +kernel
def t151967 : CertTree := (.branch false t182360 [(2,t182361),(8,t182362)])
theorem t151967_ok : checkTreeNode 12 85 12 [3,1,0,10,5,8,11,6,0,7,2] [] [] t151967 = true := by
  dsimp only [t151967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182360_ok,t182361_ok,t182362_ok]
  decide +kernel
def t151966 : CertTree := (.conflictDup 0 3 3 5)
theorem t151966_ok : checkTreeNode 12 85 12 [3,1,11,10,5,8,0,6,0,7,2] [] [] t151966 = true := by
  decide +kernel
def t151965 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151965_ok : checkTreeNode 12 85 12 [3,1,0,10,5,8,0,6,0,7,2] [11] [] t151965 = true := by
  decide +kernel
def t151964 : CertTree := (.conflictDup 6 8 8 10)
theorem t151964_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,11,6,10,7,2] [] [] t151964 = true := by
  decide +kernel
def t151963 : CertTree := (.conflictDup 4 6 7 9)
theorem t151963_ok : checkTreeNode 12 85 12 [3,1,0,8,5,11,0,6,10,7,2] [] [] t151963 = true := by
  decide +kernel
def t151962 : CertTree := (.conflictDup 2 4 8 11)
theorem t151962_ok : checkTreeNode 12 85 12 [3,1,11,8,5,0,0,6,10,7,2] [] [] t151962 = true := by
  decide +kernel
def t151961 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151961_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,0,6,10,7,2] [11] [] t151961 = true := by
  decide +kernel
def t151960 : CertTree := (.branch false t182357 [(2,t182358),(5,t182359)])
theorem t151960_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,10,6,11,7,2] [] [] t151960 = true := by
  dsimp only [t151960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182357_ok,t182358_ok,t182359_ok]
  decide +kernel
def t151959 : CertTree := (.conflictDup 4 6 6 8)
theorem t151959_ok : checkTreeNode 12 85 12 [3,1,0,8,5,11,10,6,0,7,2] [] [] t151959 = true := by
  decide +kernel
def t151958 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t151958_ok : checkTreeNode 12 85 12 [3,1,11,8,5,0,10,6,0,7,2] [] [] t151958 = true := by
  decide +kernel
def t151957 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151957_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,10,6,0,7,2] [11] [] t151957 = true := by
  decide +kernel
def t151956 : CertTree := (.branch false t182354 [(2,t182355),(6,t182356)])
theorem t151956_ok : checkTreeNode 12 85 12 [3,1,0,8,5,10,0,6,11,7,2] [] [] t151956 = true := by
  dsimp only [t151956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182354_ok,t182355_ok,t182356_ok]
  decide +kernel
def t151955 : CertTree := (.branch false t182351 [(2,t182352),(8,t182353)])
theorem t151955_ok : checkTreeNode 12 85 12 [3,1,0,8,5,10,11,6,0,7,2] [] [] t151955 = true := by
  dsimp only [t151955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182351_ok,t182352_ok,t182353_ok]
  decide +kernel
def t151954 : CertTree := (.conflictDup 0 3 4 6)
theorem t151954_ok : checkTreeNode 12 85 12 [3,1,11,8,5,10,0,6,0,7,2] [] [] t151954 = true := by
  decide +kernel
def t151953 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151953_ok : checkTreeNode 12 85 12 [3,1,0,8,5,10,0,6,0,7,2] [11] [] t151953 = true := by
  decide +kernel
def t151952 : CertTree := (.conflictDup 6 8 8 11)
theorem t151952_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,11,6,7,8,2] [] [] t151952 = true := by
  decide +kernel
def t151951 : CertTree := (.branch false t182348 [(2,t182349),(6,t182350)])
theorem t151951_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,0,6,7,8,2] [] [] t151951 = true := by
  dsimp only [t151951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182348_ok,t182349_ok,t182350_ok]
  decide +kernel
def t151950 : CertTree := (.conflictDup 0 3 8 10)
theorem t151950_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,0,6,7,8,2] [] [] t151950 = true := by
  decide +kernel
def t151949 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t151949_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,0,6,7,8,2] [11] [] t151949 = true := by
  decide +kernel
def t151948 : CertTree := (.conflictDup 6 8 8 11)
theorem t151948_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,11,6,7,8,2] [] [] t151948 = true := by
  decide +kernel
def t151947 : CertTree := (.branch false t182345 [(2,t182346),(6,t182347)])
theorem t151947_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,0,6,7,8,2] [] [] t151947 = true := by
  dsimp only [t151947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182345_ok,t182346_ok,t182347_ok]
  decide +kernel
def t151946 : CertTree := (.conflictDup 0 3 8 10)
theorem t151946_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,0,6,7,8,2] [] [] t151946 = true := by
  decide +kernel
def t151945 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151945_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,0,6,7,8,2] [11] [] t151945 = true := by
  decide +kernel
def t151944 : CertTree := (.conflictDup 4 7 7 10)
theorem t151944_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,7,6,9,8,2] [] [] t151944 = true := by
  decide +kernel
def t151943 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t151943_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,7,6,9,8,2] [] [] t151943 = true := by
  decide +kernel
def t151942 : CertTree := (.conflictDup 0 3 7 9)
theorem t151942_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,7,6,9,8,2] [] [] t151942 = true := by
  decide +kernel
def t151941 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151941_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,7,6,9,8,2] [11] [] t151941 = true := by
  decide +kernel
def t151940 : CertTree := (.conflictDup 4 7 8 11)
theorem t151940_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,7,6,11,8,2] [] [] t151940 = true := by
  decide +kernel
def t151939 : CertTree := (.conflictDup 3 5 5 7)
theorem t151939_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,7,6,0,8,2] [] [] t151939 = true := by
  decide +kernel
def t151938 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t151938_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,7,6,0,8,2] [] [] t151938 = true := by
  decide +kernel
def t151937 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151937_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,7,6,0,8,2] [11] [] t151937 = true := by
  decide +kernel
def t151936 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t151936_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,7,6,11,8,2] [] [] t151936 = true := by
  decide +kernel
def t151935 : CertTree := (.branch false t182342 [(2,t182343),(8,t182344)])
theorem t151935_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,7,6,0,8,2] [] [] t151935 = true := by
  dsimp only [t151935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182342_ok,t182343_ok,t182344_ok]
  decide +kernel
def t151934 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t151934_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,7,6,0,8,2] [] [] t151934 = true := by
  decide +kernel
def t151933 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151933_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,7,6,0,8,2] [11] [] t151933 = true := by
  decide +kernel
def t151932 : CertTree := (.conflictDup 6 8 8 10)
theorem t151932_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,11,6,9,8,2] [] [] t151932 = true := by
  decide +kernel
def t151931 : CertTree := (.conflictDup 3 6 7 10)
theorem t151931_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,0,6,9,8,2] [] [] t151931 = true := by
  decide +kernel
def t151930 : CertTree := (.conflictDup 0 3 7 9)
theorem t151930_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,0,6,9,8,2] [] [] t151930 = true := by
  decide +kernel
def t151929 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t151929_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,0,6,9,8,2] [11] [] t151929 = true := by
  decide +kernel
def t151928 : CertTree := (.conflictDup 4 7 8 11)
theorem t151928_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,9,6,11,8,2] [] [] t151928 = true := by
  decide +kernel
def t151927 : CertTree := (.conflictDup 3 5 5 7)
theorem t151927_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,9,6,0,8,2] [] [] t151927 = true := by
  decide +kernel
def t151926 : CertTree := (.conflictDup 0 3 6 8)
theorem t151926_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,9,6,0,8,2] [] [] t151926 = true := by
  decide +kernel
def t151925 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151925_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,9,6,0,8,2] [11] [] t151925 = true := by
  decide +kernel
def t151924 : CertTree := (.conflictDup 3 6 8 11)
theorem t151924_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,6,11,8,2] [] [] t151924 = true := by
  decide +kernel
def t151923 : CertTree := (.advance 4 6 t182341)
theorem t151923_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,11,6,0,8,2] [] [] t151923 = true := by
  dsimp only [t151923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182341_ok]
  decide +kernel
def t151922 : CertTree := (.conflictDup 1 3 4 6)
theorem t151922_ok : checkTreeNode 12 85 12 [3,1,11,9,5,7,0,6,0,8,2] [] [] t151922 = true := by
  decide +kernel
def t151921 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151921_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,6,0,8,2] [11] [] t151921 = true := by
  decide +kernel
def t151920 : CertTree := (.advance 4 6 t182340)
theorem t151920_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,0,6,8,9,2] [] [] t151920 = true := by
  dsimp only [t151920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182340_ok]
  decide +kernel
def t151919 : CertTree := (.advance 4 6 t182339)
theorem t151919_ok : checkTreeNode 12 85 12 [3,1,0,8,5,7,0,6,10,9,2] [] [] t151919 = true := by
  dsimp only [t151919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182339_ok]
  decide +kernel
def t151918 : CertTree := (.conflictDup 6 8 8 10)
theorem t151918_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,11,6,9,8,2] [] [] t151918 = true := by
  decide +kernel
def t151917 : CertTree := (.conflictDup 3 6 7 10)
theorem t151917_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,0,6,9,8,2] [] [] t151917 = true := by
  decide +kernel
def t151916 : CertTree := (.conflictDup 1 4 8 11)
theorem t151916_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,0,6,9,8,2] [] [] t151916 = true := by
  decide +kernel
def t151915 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151915_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,0,6,9,8,2] [11] [] t151915 = true := by
  decide +kernel
def t151914 : CertTree := (.advance 3 5 t182338)
theorem t151914_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,6,11,8,2] [] [] t151914 = true := by
  dsimp only [t151914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182338_ok]
  decide +kernel
def t151913 : CertTree := (.advance 3 5 t182337)
theorem t151913_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,9,6,0,8,2] [] [] t151913 = true := by
  dsimp only [t151913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182337_ok]
  decide +kernel
def t151912 : CertTree := (.conflictDup 0 3 6 8)
theorem t151912_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,9,6,0,8,2] [] [] t151912 = true := by
  decide +kernel
def t151911 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151911_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,6,0,8,2] [11] [] t151911 = true := by
  decide +kernel
def t151910 : CertTree := (.conflictDup 3 6 8 11)
theorem t151910_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,0,6,11,8,2] [] [] t151910 = true := by
  decide +kernel
def t151909 : CertTree := (.advance 3 5 t182336)
theorem t151909_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,11,6,0,8,2] [] [] t151909 = true := by
  dsimp only [t151909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182336_ok]
  decide +kernel
def t151908 : CertTree := (.conflictDup 1 3 3 5)
theorem t151908_ok : checkTreeNode 12 85 12 [3,1,11,7,5,9,0,6,0,8,2] [] [] t151908 = true := by
  decide +kernel
def t151907 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151907_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,0,6,0,8,2] [11] [] t151907 = true := by
  decide +kernel
def t151906 : CertTree := (.advance 3 5 t182335)
theorem t151906_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,0,6,8,9,2] [] [] t151906 = true := by
  dsimp only [t151906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182335_ok]
  decide +kernel
def t151905 : CertTree := (.advance 3 5 t182334)
theorem t151905_ok : checkTreeNode 12 85 12 [3,1,0,7,5,8,0,6,10,9,2] [] [] t151905 = true := by
  dsimp only [t151905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182334_ok]
  decide +kernel
def t112283 : CertTree := (.branch false t151989 [(2,t151990),(3,t151991),(5,t151992)])
theorem t112283_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,10,6,8,7,2] [] [] t112283 = true := by
  dsimp only [t112283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151989_ok,t151990_ok,t151991_ok,t151992_ok]
  decide +kernel
def t112282 : CertTree := (.conflictDup 4 6 8 10)
theorem t112282_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,0,6,8,7,2] [] [] t112282 = true := by
  decide +kernel
def t112281 : CertTree := (.conflictDup 3 5 8 10)
theorem t112281_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,0,6,8,7,2] [] [] t112281 = true := by
  decide +kernel
def t112280 : CertTree := (.conflictDup 0 3 7 9)
theorem t112280_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,0,6,8,7,2] [] [] t112280 = true := by
  decide +kernel
def t112279 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t112279_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,0,6,8,7,2] [10] [] t112279 = true := by
  decide +kernel
def t112278 : CertTree := (.branch false t151985 [(2,t151986),(3,t151987),(5,t151988)])
theorem t112278_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,8,6,10,7,2] [] [] t112278 = true := by
  dsimp only [t112278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151985_ok,t151986_ok,t151987_ok,t151988_ok]
  decide +kernel
def t112277 : CertTree := (.branch false t151981 [(2,t151982),(3,t151983),(8,t151984)])
theorem t112277_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,8,6,0,7,2] [] [] t112277 = true := by
  dsimp only [t112277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151981_ok,t151982_ok,t151983_ok,t151984_ok]
  decide +kernel
def t112276 : CertTree := (.branch false t151977 [(2,t151978),(5,t151979),(8,t151980)])
theorem t112276_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,8,6,0,7,2] [] [] t112276 = true := by
  dsimp only [t112276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151977_ok,t151978_ok,t151979_ok,t151980_ok]
  decide +kernel
def t112275 : CertTree := (.conflictDup 0 3 6 8)
theorem t112275_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,8,6,0,7,2] [] [] t112275 = true := by
  decide +kernel
def t112274 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112274_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,8,6,0,7,2] [10] [] t112274 = true := by
  decide +kernel
def t112273 : CertTree := (.branch false t151973 [(2,t151974),(3,t151975),(6,t151976)])
theorem t112273_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,0,6,10,7,2] [] [] t112273 = true := by
  dsimp only [t112273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151973_ok,t151974_ok,t151975_ok,t151976_ok]
  decide +kernel
def t112272 : CertTree := (.branch false t151969 [(2,t151970),(3,t151971),(8,t151972)])
theorem t112272_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,10,6,0,7,2] [] [] t112272 = true := by
  dsimp only [t112272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151969_ok,t151970_ok,t151971_ok,t151972_ok]
  decide +kernel
def t112271 : CertTree := (.branch false t151965 [(2,t151966),(6,t151967),(8,t151968)])
theorem t112271_ok : checkTreeNode 12 85 11 [3,1,0,10,5,8,0,6,0,7,2] [] [] t112271 = true := by
  dsimp only [t112271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151965_ok,t151966_ok,t151967_ok,t151968_ok]
  decide +kernel
def t112270 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t112270_ok : checkTreeNode 12 85 11 [3,1,10,0,5,8,0,6,0,7,2] [] [] t112270 = true := by
  decide +kernel
def t112269 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112269_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,0,6,0,7,2] [10] [] t112269 = true := by
  decide +kernel
def t112268 : CertTree := (.branch false t151961 [(2,t151962),(5,t151963),(6,t151964)])
theorem t112268_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,0,6,10,7,2] [] [] t112268 = true := by
  dsimp only [t112268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151961_ok,t151962_ok,t151963_ok,t151964_ok]
  decide +kernel
def t112267 : CertTree := (.branch false t151957 [(2,t151958),(5,t151959),(8,t151960)])
theorem t112267_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,10,6,0,7,2] [] [] t112267 = true := by
  dsimp only [t112267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151957_ok,t151958_ok,t151959_ok,t151960_ok]
  decide +kernel
def t112266 : CertTree := (.branch false t151953 [(2,t151954),(6,t151955),(8,t151956)])
theorem t112266_ok : checkTreeNode 12 85 11 [3,1,0,8,5,10,0,6,0,7,2] [] [] t112266 = true := by
  dsimp only [t112266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151953_ok,t151954_ok,t151955_ok,t151956_ok]
  decide +kernel
def t112265 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t112265_ok : checkTreeNode 12 85 11 [3,1,10,8,5,0,0,6,0,7,2] [] [] t112265 = true := by
  decide +kernel
def t112264 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112264_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,0,6,0,7,2] [10] [] t112264 = true := by
  decide +kernel
def t112263 : CertTree := (.branch false t151949 [(2,t151950),(3,t151951),(6,t151952)])
theorem t112263_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,0,6,7,8,2] [] [] t112263 = true := by
  dsimp only [t112263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151949_ok,t151950_ok,t151951_ok,t151952_ok]
  decide +kernel
def t112262 : CertTree := (.branch false t151945 [(2,t151946),(5,t151947),(6,t151948)])
theorem t112262_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,0,6,7,8,2] [] [] t112262 = true := by
  dsimp only [t112262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151945_ok,t151946_ok,t151947_ok,t151948_ok]
  decide +kernel
def t112261 : CertTree := (.branch false t151941 [(2,t151942),(3,t151943),(5,t151944)])
theorem t112261_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,6,9,8,2] [] [] t112261 = true := by
  dsimp only [t112261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151941_ok,t151942_ok,t151943_ok,t151944_ok]
  decide +kernel
def t112260 : CertTree := (.branch false t151937 [(2,t151938),(3,t151939),(8,t151940)])
theorem t112260_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,7,6,0,8,2] [] [] t112260 = true := by
  dsimp only [t112260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151937_ok,t151938_ok,t151939_ok,t151940_ok]
  decide +kernel
def t112259 : CertTree := (.branch false t151933 [(2,t151934),(5,t151935),(8,t151936)])
theorem t112259_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,7,6,0,8,2] [] [] t112259 = true := by
  dsimp only [t112259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151933_ok,t151934_ok,t151935_ok,t151936_ok]
  decide +kernel
def t112258 : CertTree := (.branch false t151929 [(2,t151930),(3,t151931),(6,t151932)])
theorem t112258_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,6,9,8,2] [] [] t112258 = true := by
  dsimp only [t112258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151929_ok,t151930_ok,t151931_ok,t151932_ok]
  decide +kernel
def t112257 : CertTree := (.branch false t151925 [(2,t151926),(3,t151927),(8,t151928)])
theorem t112257_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,9,6,0,8,2] [] [] t112257 = true := by
  dsimp only [t112257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151925_ok,t151926_ok,t151927_ok,t151928_ok]
  decide +kernel
def t112256 : CertTree := (.branch false t151921 [(2,t151922),(6,t151923),(8,t151924)])
theorem t112256_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,0,6,0,8,2] [] [] t112256 = true := by
  dsimp only [t112256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151921_ok,t151922_ok,t151923_ok,t151924_ok]
  decide +kernel
def t112255 : CertTree := (.conflictDup 5 7 8 10)
theorem t112255_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,10,6,8,9,2] [] [] t112255 = true := by
  decide +kernel
def t112254 : CertTree := (.advance 9 11 t151920)
theorem t112254_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,0,6,8,9,2] [] [] t112254 = true := by
  dsimp only [t112254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151920_ok]
  decide +kernel
def t112253 : CertTree := (.conflictDup 1 3 9 11)
theorem t112253_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,0,6,8,9,2] [] [] t112253 = true := by
  decide +kernel
def t112252 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112252_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,6,8,9,2] [10] [] t112252 = true := by
  decide +kernel
def t112251 : CertTree := (.conflictDup 5 8 8 11)
theorem t112251_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,8,6,10,9,2] [] [] t112251 = true := by
  decide +kernel
def t112250 : CertTree := (.conflictDup 3 5 5 7)
theorem t112250_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,8,6,0,9,2] [] [] t112250 = true := by
  decide +kernel
def t112249 : CertTree := (.conflictDup 1 3 9 11)
theorem t112249_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,8,6,0,9,2] [] [] t112249 = true := by
  decide +kernel
def t112248 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t112248_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,8,6,0,9,2] [10] [] t112248 = true := by
  decide +kernel
def t112247 : CertTree := (.advance 9 11 t151919)
theorem t112247_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,6,10,9,2] [] [] t112247 = true := by
  dsimp only [t112247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151919_ok]
  decide +kernel
def t112246 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112246_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,10,6,0,9,2] [] [] t112246 = true := by
  decide +kernel
def t112245 : CertTree := (.conflictDup 1 3 9 11)
theorem t112245_ok : checkTreeNode 12 85 11 [3,1,10,8,5,7,0,6,0,9,2] [] [] t112245 = true := by
  decide +kernel
def t112244 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t112244_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,6,0,9,2] [10] [] t112244 = true := by
  decide +kernel
def t112243 : CertTree := (.conflictDup 4 6 9 11)
theorem t112243_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,6,9,10,2] [] [] t112243 = true := by
  decide +kernel
def t112242 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112242_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,10,6,9,0,2] [] [] t112242 = true := by
  decide +kernel
def t112241 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t112241_ok : checkTreeNode 12 85 11 [3,1,10,8,5,7,0,6,9,0,2] [] [] t112241 = true := by
  decide +kernel
def t112240 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112240_ok : checkTreeNode 12 85 11 [3,1,0,8,5,7,0,6,9,0,2] [10] [] t112240 = true := by
  decide +kernel
def t112239 : CertTree := (.branch false t151915 [(2,t151916),(5,t151917),(6,t151918)])
theorem t112239_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,6,9,8,2] [] [] t112239 = true := by
  dsimp only [t112239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151915_ok,t151916_ok,t151917_ok,t151918_ok]
  decide +kernel
def t112238 : CertTree := (.branch false t151911 [(2,t151912),(5,t151913),(8,t151914)])
theorem t112238_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,9,6,0,8,2] [] [] t112238 = true := by
  dsimp only [t112238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151911_ok,t151912_ok,t151913_ok,t151914_ok]
  decide +kernel
def t112237 : CertTree := (.branch false t151907 [(2,t151908),(6,t151909),(8,t151910)])
theorem t112237_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,0,6,0,8,2] [] [] t112237 = true := by
  dsimp only [t112237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151907_ok,t151908_ok,t151909_ok,t151910_ok]
  decide +kernel
def t112236 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t112236_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,10,6,8,9,2] [] [] t112236 = true := by
  decide +kernel
def t112235 : CertTree := (.advance 9 11 t151906)
theorem t112235_ok : checkTreeNode 12 85 11 [3,1,0,7,5,10,0,6,8,9,2] [] [] t112235 = true := by
  dsimp only [t112235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151906_ok]
  decide +kernel
def t112234 : CertTree := (.conflictDup 1 3 9 11)
theorem t112234_ok : checkTreeNode 12 85 11 [3,1,10,7,5,0,0,6,8,9,2] [] [] t112234 = true := by
  decide +kernel
def t112233 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112233_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,6,8,9,2] [10] [] t112233 = true := by
  decide +kernel
def t112232 : CertTree := (.advance 9 11 t151905)
theorem t112232_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,6,10,9,2] [] [] t112232 = true := by
  dsimp only [t112232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151905_ok]
  decide +kernel
def t112231 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112231_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,10,6,0,9,2] [] [] t112231 = true := by
  decide +kernel
def t112230 : CertTree := (.conflictDup 1 3 9 11)
theorem t112230_ok : checkTreeNode 12 85 11 [3,1,10,7,5,8,0,6,0,9,2] [] [] t112230 = true := by
  decide +kernel
def t112229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t112229_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,6,0,9,2] [10] [] t112229 = true := by
  decide +kernel
def t112228 : CertTree := (.conflictDup 3 5 9 11)
theorem t112228_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,6,9,10,2] [] [] t112228 = true := by
  decide +kernel
def t112227 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t112227_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,10,6,9,0,2] [] [] t112227 = true := by
  decide +kernel
def t112226 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t112226_ok : checkTreeNode 12 85 11 [3,1,10,7,5,8,0,6,9,0,2] [] [] t112226 = true := by
  decide +kernel
def t112225 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112225_ok : checkTreeNode 12 85 11 [3,1,0,7,5,8,0,6,9,0,2] [10] [] t112225 = true := by
  decide +kernel
def t73741 : CertTree := (.branch false t112279 [(2,t112280),(3,t112281),(5,t112282),(6,t112283)])
theorem t73741_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,6,8,7,2] [] [] t73741 = true := by
  dsimp only [t73741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112279_ok,t112280_ok,t112281_ok,t112282_ok,t112283_ok]
  decide +kernel
def t73740 : CertTree := (.branch false t112274 [(2,t112275),(3,t112276),(5,t112277),(8,t112278)])
theorem t73740_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,8,6,0,7,2] [] [] t73740 = true := by
  dsimp only [t73740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112274_ok,t112275_ok,t112276_ok,t112277_ok,t112278_ok]
  decide +kernel
def t73739 : CertTree := (.branch false t112269 [(2,t112270),(3,t112271),(6,t112272),(8,t112273)])
theorem t73739_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,0,6,0,7,2] [] [] t73739 = true := by
  dsimp only [t73739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112269_ok,t112270_ok,t112271_ok,t112272_ok,t112273_ok]
  decide +kernel
def t73738 : CertTree := (.branch false t112264 [(2,t112265),(5,t112266),(6,t112267),(8,t112268)])
theorem t73738_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,0,6,0,7,2] [] [] t73738 = true := by
  dsimp only [t73738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112264_ok,t112265_ok,t112266_ok,t112267_ok,t112268_ok]
  decide +kernel
def t73737 : CertTree := (.conflictDup 6 8 8 10)
theorem t73737_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,9,6,7,8,2] [] [] t73737 = true := by
  decide +kernel
def t73736 : CertTree := (.advance 9 11 t112263)
theorem t73736_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,0,6,7,8,2] [] [] t73736 = true := by
  dsimp only [t73736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112263_ok]
  decide +kernel
def t73735 : CertTree := (.advance 9 11 t112262)
theorem t73735_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,0,6,7,8,2] [] [] t73735 = true := by
  dsimp only [t73735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112262_ok]
  decide +kernel
def t73734 : CertTree := (.conflictDup 1 3 9 11)
theorem t73734_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,0,6,7,8,2] [] [] t73734 = true := by
  decide +kernel
def t73733 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t73733_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,0,6,7,8,2] [9] [] t73733 = true := by
  decide +kernel
def t73732 : CertTree := (.advance 9 11 t112261)
theorem t73732_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,6,9,8,2] [] [] t73732 = true := by
  dsimp only [t73732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112261_ok]
  decide +kernel
def t73731 : CertTree := (.advance 9 11 t112260)
theorem t73731_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,7,6,0,8,2] [] [] t73731 = true := by
  dsimp only [t73731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112260_ok]
  decide +kernel
def t73730 : CertTree := (.advance 9 11 t112259)
theorem t73730_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,7,6,0,8,2] [] [] t73730 = true := by
  dsimp only [t73730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112259_ok]
  decide +kernel
def t73729 : CertTree := (.conflictDup 1 3 9 11)
theorem t73729_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,7,6,0,8,2] [] [] t73729 = true := by
  decide +kernel
def t73728 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73728_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,6,0,8,2] [9] [] t73728 = true := by
  decide +kernel
def t73727 : CertTree := (.advance 9 11 t112258)
theorem t73727_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,6,9,8,2] [] [] t73727 = true := by
  dsimp only [t73727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112258_ok]
  decide +kernel
def t73726 : CertTree := (.advance 9 11 t112257)
theorem t73726_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,9,6,0,8,2] [] [] t73726 = true := by
  dsimp only [t73726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112257_ok]
  decide +kernel
def t73725 : CertTree := (.advance 9 11 t112256)
theorem t73725_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,0,6,0,8,2] [] [] t73725 = true := by
  dsimp only [t73725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112256_ok]
  decide +kernel
def t73724 : CertTree := (.conflictDup 1 3 9 11)
theorem t73724_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,0,6,0,8,2] [] [] t73724 = true := by
  decide +kernel
def t73723 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t73723_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,6,0,8,2] [9] [] t73723 = true := by
  decide +kernel
def t73722 : CertTree := (.branch false t112252 [(2,t112253),(3,t112254),(6,t112255)])
theorem t73722_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,6,8,9,2] [] [] t73722 = true := by
  dsimp only [t73722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112252_ok,t112253_ok,t112254_ok,t112255_ok]
  decide +kernel
def t73721 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73721_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,9,6,8,0,2] [] [] t73721 = true := by
  decide +kernel
def t73720 : CertTree := (.conflictDup 3 5 7 9)
theorem t73720_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,0,6,8,0,2] [] [] t73720 = true := by
  decide +kernel
def t73719 : CertTree := (.dual 10005 [(556,p 0xb96a48b520b92730939478c41862083102),(2777,p 0x16a50739c2108),(556,p 0x39ce)] [])
theorem t73719_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,0,6,8,0,2] [] [] t73719 = true := by
  decide +kernel
def t73718 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t73718_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,6,8,0,2] [9] [] t73718 = true := by
  decide +kernel
def t73717 : CertTree := (.branch false t112248 [(2,t112249),(3,t112250),(8,t112251)])
theorem t73717_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,8,6,0,9,2] [] [] t73717 = true := by
  dsimp only [t73717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112248_ok,t112249_ok,t112250_ok,t112251_ok]
  decide +kernel
def t73716 : CertTree := (.conflictDup 5 7 7 9)
theorem t73716_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,8,6,9,0,2] [] [] t73716 = true := by
  decide +kernel
def t73715 : CertTree := (.conflictDup 3 5 6 8)
theorem t73715_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,8,6,0,0,2] [] [] t73715 = true := by
  decide +kernel
def t73714 : CertTree := (.dual 5000 [(357,p 0x2eb92940949c68a41852082902),(1786,p 0x5c94a42108)] [])
theorem t73714_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,8,6,0,0,2] [] [] t73714 = true := by
  decide +kernel
def t73713 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t73713_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,8,6,0,0,2] [9] [] t73713 = true := by
  decide +kernel
def t73712 : CertTree := (.branch false t112244 [(2,t112245),(6,t112246),(8,t112247)])
theorem t73712_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,0,6,0,9,2] [] [] t73712 = true := by
  dsimp only [t73712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112244_ok,t112245_ok,t112246_ok,t112247_ok]
  decide +kernel
def t73711 : CertTree := (.branch false t112240 [(2,t112241),(6,t112242),(9,t112243)])
theorem t73711_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,0,6,9,0,2] [] [] t73711 = true := by
  dsimp only [t73711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112240_ok,t112241_ok,t112242_ok,t112243_ok]
  decide +kernel
def t73710 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t73710_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,9,6,0,0,2] [] [] t73710 = true := by
  decide +kernel
def t73709 : CertTree := (.conflictDup 0 3 3 5)
theorem t73709_ok : checkTreeNode 12 85 10 [3,1,9,8,5,7,0,6,0,0,2] [] [] t73709 = true := by
  decide +kernel
def t73708 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73708_ok : checkTreeNode 12 85 10 [3,1,0,8,5,7,0,6,0,0,2] [9] [] t73708 = true := by
  decide +kernel
def t73707 : CertTree := (.advance 9 11 t112239)
theorem t73707_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,6,9,8,2] [] [] t73707 = true := by
  dsimp only [t73707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112239_ok]
  decide +kernel
def t73706 : CertTree := (.advance 9 11 t112238)
theorem t73706_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,9,6,0,8,2] [] [] t73706 = true := by
  dsimp only [t73706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112238_ok]
  decide +kernel
def t73705 : CertTree := (.advance 9 11 t112237)
theorem t73705_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,0,6,0,8,2] [] [] t73705 = true := by
  dsimp only [t73705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112237_ok]
  decide +kernel
def t73704 : CertTree := (.conflictDup 1 3 9 11)
theorem t73704_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,0,6,0,8,2] [] [] t73704 = true := by
  decide +kernel
def t73703 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73703_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,6,0,8,2] [9] [] t73703 = true := by
  decide +kernel
def t73702 : CertTree := (.branch false t112233 [(2,t112234),(5,t112235),(6,t112236)])
theorem t73702_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,6,8,9,2] [] [] t73702 = true := by
  dsimp only [t73702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112233_ok,t112234_ok,t112235_ok,t112236_ok]
  decide +kernel
def t73701 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73701_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,9,6,8,0,2] [] [] t73701 = true := by
  decide +kernel
def t73700 : CertTree := (.conflictDup 4 6 7 9)
theorem t73700_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,0,6,8,0,2] [] [] t73700 = true := by
  decide +kernel
def t73699 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t73699_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,0,6,8,0,2] [] [] t73699 = true := by
  decide +kernel
def t73698 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73698_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,6,8,0,2] [9] [] t73698 = true := by
  decide +kernel
def t73697 : CertTree := (.branch false t112229 [(2,t112230),(6,t112231),(8,t112232)])
theorem t73697_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,0,6,0,9,2] [] [] t73697 = true := by
  dsimp only [t73697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112229_ok,t112230_ok,t112231_ok,t112232_ok]
  decide +kernel
def t73696 : CertTree := (.branch false t112225 [(2,t112226),(6,t112227),(9,t112228)])
theorem t73696_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,0,6,9,0,2] [] [] t73696 = true := by
  dsimp only [t73696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112225_ok,t112226_ok,t112227_ok,t112228_ok]
  decide +kernel
def t73695 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t73695_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,9,6,0,0,2] [] [] t73695 = true := by
  decide +kernel
def t73694 : CertTree := (.conflictDup 0 3 4 6)
theorem t73694_ok : checkTreeNode 12 85 10 [3,1,9,7,5,8,0,6,0,0,2] [] [] t73694 = true := by
  decide +kernel
def t73693 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73693_ok : checkTreeNode 12 85 10 [3,1,0,7,5,8,0,6,0,0,2] [9] [] t73693 = true := by
  decide +kernel
def t39764 : CertTree := (.advance 9 11 t73741)
theorem t39764_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,6,8,7,2] [] [] t39764 = true := by
  dsimp only [t39764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73741_ok]
  decide +kernel
def t39763 : CertTree := (.advance 9 11 t73740)
theorem t39763_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,8,6,0,7,2] [] [] t39763 = true := by
  dsimp only [t39763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73740_ok]
  decide +kernel
def t39762 : CertTree := (.advance 9 11 t73739)
theorem t39762_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,0,6,0,7,2] [] [] t39762 = true := by
  dsimp only [t39762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73739_ok]
  decide +kernel
def t39761 : CertTree := (.advance 9 11 t73738)
theorem t39761_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,0,6,0,7,2] [] [] t39761 = true := by
  dsimp only [t39761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73738_ok]
  decide +kernel
def t39760 : CertTree := (.conflictDup 1 3 9 11)
theorem t39760_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,0,6,0,7,2] [] [] t39760 = true := by
  decide +kernel
def t39759 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39759_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,6,0,7,2] [8] [] t39759 = true := by
  decide +kernel
def t39758 : CertTree := (.branch false t73733 [(2,t73734),(3,t73735),(5,t73736),(6,t73737)])
theorem t39758_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,6,7,8,2] [] [] t39758 = true := by
  dsimp only [t39758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73733_ok,t73734_ok,t73735_ok,t73736_ok,t73737_ok]
  decide +kernel
def t39757 : CertTree := (.dual 10003 [(213,p 0x172d4916a40b51c992628f2c518828c2),(638,p 0x172d4916a40b51c990628d2c518828c2),(213,p 0x172d4916a40b51c990628d2c518820c2),(213,p 0xb96a48b52088e628b1c318818c2)] [])
theorem t39757_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,8,6,7,0,2] [] [] t39757 = true := by
  decide +kernel
def t39756 : CertTree := (.conflictDup 4 6 7 9)
theorem t39756_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,0,6,7,0,2] [] [] t39756 = true := by
  decide +kernel
def t39755 : CertTree := (.conflictDup 3 5 7 9)
theorem t39755_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,0,6,7,0,2] [] [] t39755 = true := by
  decide +kernel
def t39754 : CertTree := (.dual 9998 [(833,p 0x172d4916a41344831468a41852082902),(1667,p 0x16a5113463142108),(833,p 0x5a943c63182108)] [])
theorem t39754_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,0,6,7,0,2] [] [] t39754 = true := by
  decide +kernel
def t39753 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t39753_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,0,6,7,0,2] [8] [] t39753 = true := by
  decide +kernel
def t39752 : CertTree := (.branch false t73728 [(2,t73729),(3,t73730),(5,t73731),(8,t73732)])
theorem t39752_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,6,0,8,2] [] [] t39752 = true := by
  dsimp only [t39752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73728_ok,t73729_ok,t73730_ok,t73731_ok,t73732_ok]
  decide +kernel
def t39751 : CertTree := (.dual 10003 [(213,p 0x172d4916a40b51c992628f2c518828c2),(638,p 0x172d4916a40b51c990628d2c518828c2),(213,p 0x172d4916a40b51c990628d2c518820c2),(213,p 0xb96a48b52088e628b1c318818c2)] [])
theorem t39751_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,6,8,0,2] [] [] t39751 = true := by
  decide +kernel
def t39750 : CertTree := (.conflictDup 4 6 6 8)
theorem t39750_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,7,6,0,0,2] [] [] t39750 = true := by
  decide +kernel
def t39749 : CertTree := (.conflictDup 3 5 6 8)
theorem t39749_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,7,6,0,0,2] [] [] t39749 = true := by
  decide +kernel
def t39748 : CertTree := (.dual 10000 [(270,p 0x175cb4a0524e4c831468a41852082902),(811,p 0x175cb4a04a4e44831468a41852082902),(270,p 0xba64a503c63142108),(1352,p 0x5c94a4318c)] [])
theorem t39748_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,7,6,0,0,2] [] [] t39748 = true := by
  decide +kernel
def t39747 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t39747_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,6,0,0,2] [8] [] t39747 = true := by
  decide +kernel
def t39746 : CertTree := (.branch false t73723 [(2,t73724),(3,t73725),(6,t73726),(8,t73727)])
theorem t39746_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,6,0,8,2] [] [] t39746 = true := by
  dsimp only [t39746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73723_ok,t73724_ok,t73725_ok,t73726_ok,t73727_ok]
  decide +kernel
def t39745 : CertTree := (.branch false t73718 [(2,t73719),(3,t73720),(6,t73721),(9,t73722)])
theorem t39745_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,6,8,0,2] [] [] t39745 = true := by
  dsimp only [t39745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73718_ok,t73719_ok,t73720_ok,t73721_ok,t73722_ok]
  decide +kernel
def t39744 : CertTree := (.branch false t73713 [(2,t73714),(3,t73715),(8,t73716),(9,t73717)])
theorem t39744_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,8,6,0,0,2] [] [] t39744 = true := by
  dsimp only [t39744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73713_ok,t73714_ok,t73715_ok,t73716_ok,t73717_ok]
  decide +kernel
def t39743 : CertTree := (.branch false t73708 [(2,t73709),(6,t73710),(8,t73711),(9,t73712)])
theorem t39743_ok : checkTreeNode 12 85 9 [3,1,0,8,5,7,0,6,0,0,2] [] [] t39743 = true := by
  dsimp only [t39743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73708_ok,t73709_ok,t73710_ok,t73711_ok,t73712_ok]
  decide +kernel
def t39742 : CertTree := (.conflictDup 0 3 4 6)
theorem t39742_ok : checkTreeNode 12 85 9 [3,1,8,0,5,7,0,6,0,0,2] [] [] t39742 = true := by
  decide +kernel
def t39741 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t39741_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,6,0,0,2] [8] [] t39741 = true := by
  decide +kernel
def t39740 : CertTree := (.branch false t73703 [(2,t73704),(5,t73705),(6,t73706),(8,t73707)])
theorem t39740_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,0,6,0,8,2] [] [] t39740 = true := by
  dsimp only [t39740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73703_ok,t73704_ok,t73705_ok,t73706_ok,t73707_ok]
  decide +kernel
def t39739 : CertTree := (.branch false t73698 [(2,t73699),(5,t73700),(6,t73701),(9,t73702)])
theorem t39739_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,0,6,8,0,2] [] [] t39739 = true := by
  dsimp only [t39739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73698_ok,t73699_ok,t73700_ok,t73701_ok,t73702_ok]
  decide +kernel
def t39738 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39738_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,8,6,0,0,2] [] [] t39738 = true := by
  decide +kernel
def t39737 : CertTree := (.branch false t73693 [(2,t73694),(6,t73695),(8,t73696),(9,t73697)])
theorem t39737_ok : checkTreeNode 12 85 9 [3,1,0,7,5,8,0,6,0,0,2] [] [] t39737 = true := by
  dsimp only [t39737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73693_ok,t73694_ok,t73695_ok,t73696_ok,t73697_ok]
  decide +kernel
def t39736 : CertTree := (.conflictDup 0 3 3 5)
theorem t39736_ok : checkTreeNode 12 85 9 [3,1,8,7,5,0,0,6,0,0,2] [] [] t39736 = true := by
  decide +kernel
def t39735 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t39735_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,0,6,0,0,2] [8] [] t39735 = true := by
  decide +kernel
def t19678 : CertTree := (.branch false t39759 [(2,t39760),(3,t39761),(5,t39762),(6,t39763),(8,t39764)])
theorem t19678_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,6,0,7,2] [] [] t19678 = true := by
  dsimp only [t19678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39759_ok,t39760_ok,t39761_ok,t39762_ok,t39763_ok,t39764_ok]
  decide +kernel
def t19677 : CertTree := (.branch false t39753 [(2,t39754),(3,t39755),(5,t39756),(6,t39757),(9,t39758)])
theorem t19677_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,6,7,0,2] [] [] t19677 = true := by
  dsimp only [t19677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39753_ok,t39754_ok,t39755_ok,t39756_ok,t39757_ok,t39758_ok]
  decide +kernel
def t19676 : CertTree := (.branch false t39747 [(2,t39748),(3,t39749),(5,t39750),(8,t39751),(9,t39752)])
theorem t19676_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,7,6,0,0,2] [] [] t19676 = true := by
  dsimp only [t19676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39747_ok,t39748_ok,t39749_ok,t39750_ok,t39751_ok,t39752_ok]
  decide +kernel
def t19675 : CertTree := (.branch false t39741 [(2,t39742),(3,t39743),(6,t39744),(8,t39745),(9,t39746)])
theorem t19675_ok : checkTreeNode 12 85 8 [3,1,0,0,5,7,0,6,0,0,2] [] [] t19675 = true := by
  dsimp only [t19675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39741_ok,t39742_ok,t39743_ok,t39744_ok,t39745_ok,t39746_ok]
  decide +kernel
def t19674 : CertTree := (.branch false t39735 [(2,t39736),(5,t39737),(6,t39738),(8,t39739),(9,t39740)])
theorem t19674_ok : checkTreeNode 12 85 8 [3,1,0,7,5,0,0,6,0,0,2] [] [] t19674 = true := by
  dsimp only [t19674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39735_ok,t39736_ok,t39737_ok,t39738_ok,t39739_ok,t39740_ok]
  decide +kernel
def t19673 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19673_ok : checkTreeNode 12 85 8 [3,1,7,0,5,0,0,6,0,0,2] [] [] t19673 = true := by
  decide +kernel
def t19672 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19672_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,6,0,0,2] [7] [] t19672 = true := by
  decide +kernel
def t9062 : CertTree := (.branch false t19672 [(2,t19673),(3,t19674),(5,t19675),(6,t19676),(8,t19677),(9,t19678)])
theorem t9062_ok : checkTreeNode 12 85 7 [3,1,0,0,5,0,0,6,0,0,2] [] [] t9062 = true := by
  dsimp only [t9062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19672_ok,t19673_ok,t19674_ok,t19675_ok,t19676_ok,t19677_ok,t19678_ok]
  decide +kernel
end Pure12L85
