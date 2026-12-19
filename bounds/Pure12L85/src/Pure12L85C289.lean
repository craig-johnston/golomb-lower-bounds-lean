import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209230 : CertTree := (.conflictDup 2 4 8 11)
theorem t209230_ok : checkTreeNode 12 85 16 [1,10,15,3,5,9,13,7,12,4,2] [] [] t209230 = true := by
  decide +kernel
def t209229 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209229_ok : checkTreeNode 12 85 16 [1,10,0,3,5,9,13,7,12,4,2] [15] [] t209229 = true := by
  decide +kernel
def t205065 : CertTree := (.conflictDup 3 6 7 11)
theorem t205065_ok : checkTreeNode 12 85 15 [1,10,0,3,5,14,12,7,9,4,2] [] [] t205065 = true := by
  decide +kernel
def t205064 : CertTree := (.conflictDup 2 5 7 11)
theorem t205064_ok : checkTreeNode 12 85 15 [1,10,14,3,5,0,12,7,9,4,2] [] [] t205064 = true := by
  decide +kernel
def t205063 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205063_ok : checkTreeNode 12 85 15 [1,10,0,3,5,0,12,7,9,4,2] [14] [] t205063 = true := by
  decide +kernel
def t205062 : CertTree := (.branch false t209229 [(2,t209230)])
theorem t205062_ok : checkTreeNode 12 85 15 [1,10,0,3,5,9,13,7,12,4,2] [] [] t205062 = true := by
  dsimp only [t205062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209229_ok,t209230_ok]
  decide +kernel
def t205061 : CertTree := (.conflictDup 5 7 7 9)
theorem t205061_ok : checkTreeNode 12 85 15 [1,10,0,3,5,14,7,12,9,4,2] [] [] t205061 = true := by
  decide +kernel
def t205060 : CertTree := (.conflictDup 1 4 7 11)
theorem t205060_ok : checkTreeNode 12 85 15 [1,10,14,3,5,0,7,12,9,4,2] [] [] t205060 = true := by
  decide +kernel
def t205059 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205059_ok : checkTreeNode 12 85 15 [1,10,0,3,5,0,7,12,9,4,2] [14] [] t205059 = true := by
  decide +kernel
def t205058 : CertTree := (.conflictDup 3 7 7 10)
theorem t205058_ok : checkTreeNode 12 85 15 [1,10,0,3,5,12,7,14,9,4,2] [] [] t205058 = true := by
  decide +kernel
def t205057 : CertTree := (.conflictDup 1 3 4 7)
theorem t205057_ok : checkTreeNode 12 85 15 [1,10,14,3,5,12,7,0,9,4,2] [] [] t205057 = true := by
  decide +kernel
def t205056 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205056_ok : checkTreeNode 12 85 15 [1,10,0,3,5,12,7,0,9,4,2] [14] [] t205056 = true := by
  decide +kernel
def t205055 : CertTree := (.conflictDup 2 4 8 11)
theorem t205055_ok : checkTreeNode 12 85 15 [1,9,14,3,5,13,7,12,11,4,2] [] [] t205055 = true := by
  decide +kernel
def t205054 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205054_ok : checkTreeNode 12 85 15 [1,9,0,3,5,13,7,12,11,4,2] [14] [] t205054 = true := by
  decide +kernel
def t205053 : CertTree := (.conflictDup 4 7 7 10)
theorem t205053_ok : checkTreeNode 12 85 15 [1,10,0,3,5,7,14,9,13,4,2] [] [] t205053 = true := by
  decide +kernel
def t205052 : CertTree := (.conflictDup 2 4 8 10)
theorem t205052_ok : checkTreeNode 12 85 15 [1,10,14,3,5,7,0,9,13,4,2] [] [] t205052 = true := by
  decide +kernel
def t205051 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205051_ok : checkTreeNode 12 85 15 [1,10,0,3,5,7,0,9,13,4,2] [14] [] t205051 = true := by
  decide +kernel
def t194135 : CertTree := (.branch false t205063 [(2,t205064),(5,t205065)])
theorem t194135_ok : checkTreeNode 12 85 14 [1,10,0,3,5,0,12,7,9,4,2] [] [] t194135 = true := by
  dsimp only [t194135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205063_ok,t205064_ok,t205065_ok]
  decide +kernel
def t194134 : CertTree := (.advance 4 6 t205062)
theorem t194134_ok : checkTreeNode 12 85 14 [1,10,0,3,5,9,13,7,12,4,2] [] [] t194134 = true := by
  dsimp only [t194134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205062_ok]
  decide +kernel
def t194133 : CertTree := (.conflictDup 2 4 8 10)
theorem t194133_ok : checkTreeNode 12 85 14 [1,10,13,3,5,9,0,7,12,4,2] [] [] t194133 = true := by
  decide +kernel
def t194132 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194132_ok : checkTreeNode 12 85 14 [1,10,0,3,5,9,0,7,12,4,2] [13] [] t194132 = true := by
  decide +kernel
def t194131 : CertTree := (.conflictDup 4 6 7 9)
theorem t194131_ok : checkTreeNode 12 85 14 [1,9,0,3,5,13,12,7,11,4,2] [] [] t194131 = true := by
  decide +kernel
def t194130 : CertTree := (.conflictDup 1 3 7 10)
theorem t194130_ok : checkTreeNode 12 85 14 [1,9,13,3,5,0,12,7,11,4,2] [] [] t194130 = true := by
  decide +kernel
def t194129 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194129_ok : checkTreeNode 12 85 14 [1,9,0,3,5,0,12,7,11,4,2] [13] [] t194129 = true := by
  decide +kernel
def t194128 : CertTree := (.conflictDup 4 6 8 10)
theorem t194128_ok : checkTreeNode 12 85 14 [1,9,0,3,5,12,11,7,13,4,2] [] [] t194128 = true := by
  decide +kernel
def t194127 : CertTree := (.conflictDup 1 5 5 8)
theorem t194127_ok : checkTreeNode 12 85 14 [1,9,13,3,5,12,11,7,0,4,2] [] [] t194127 = true := by
  decide +kernel
def t194126 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194126_ok : checkTreeNode 12 85 14 [1,9,0,3,5,12,11,7,0,4,2] [13] [] t194126 = true := by
  decide +kernel
def t194125 : CertTree := (.branch false t205059 [(2,t205060),(5,t205061)])
theorem t194125_ok : checkTreeNode 12 85 14 [1,10,0,3,5,0,7,12,9,4,2] [] [] t194125 = true := by
  dsimp only [t194125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205059_ok,t205060_ok,t205061_ok]
  decide +kernel
def t194124 : CertTree := (.branch false t205056 [(2,t205057),(7,t205058)])
theorem t194124_ok : checkTreeNode 12 85 14 [1,10,0,3,5,12,7,0,9,4,2] [] [] t194124 = true := by
  dsimp only [t194124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205056_ok,t205057_ok,t205058_ok]
  decide +kernel
def t194123 : CertTree := (.branch false t205054 [(2,t205055)])
theorem t194123_ok : checkTreeNode 12 85 14 [1,9,0,3,5,13,7,12,11,4,2] [] [] t194123 = true := by
  dsimp only [t194123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205054_ok,t205055_ok]
  decide +kernel
def t194122 : CertTree := (.conflictDup 0 3 7 9)
theorem t194122_ok : checkTreeNode 12 85 14 [1,9,13,3,5,0,7,12,11,4,2] [] [] t194122 = true := by
  decide +kernel
def t194121 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194121_ok : checkTreeNode 12 85 14 [1,9,0,3,5,0,7,12,11,4,2] [13] [] t194121 = true := by
  decide +kernel
def t194120 : CertTree := (.conflictDup 5 7 8 11)
theorem t194120_ok : checkTreeNode 12 85 14 [1,9,0,3,5,12,7,11,13,4,2] [] [] t194120 = true := by
  decide +kernel
def t194119 : CertTree := (.conflictDup 1 5 5 8)
theorem t194119_ok : checkTreeNode 12 85 14 [1,9,13,3,5,12,7,11,0,4,2] [] [] t194119 = true := by
  decide +kernel
def t194118 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194118_ok : checkTreeNode 12 85 14 [1,9,0,3,5,12,7,11,0,4,2] [13] [] t194118 = true := by
  decide +kernel
def t194117 : CertTree := (.branch false t205051 [(2,t205052),(6,t205053)])
theorem t194117_ok : checkTreeNode 12 85 14 [1,10,0,3,5,7,0,9,13,4,2] [] [] t194117 = true := by
  dsimp only [t194117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205051_ok,t205052_ok,t205053_ok]
  decide +kernel
def t194116 : CertTree := (.dual 10 [(1,p 0x5cb4a04a4e34518828c2)] [])
theorem t194116_ok : checkTreeNode 12 85 14 [1,10,0,3,5,7,13,9,0,4,2] [] [] t194116 = true := by
  decide +kernel
def t194115 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t194115_ok : checkTreeNode 12 85 14 [1,10,13,3,5,7,0,9,0,4,2] [] [] t194115 = true := by
  decide +kernel
def t194114 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194114_ok : checkTreeNode 12 85 14 [1,10,0,3,5,7,0,9,0,4,2] [13] [] t194114 = true := by
  decide +kernel
def t172460 : CertTree := (.advance 8 10 t194135)
theorem t172460_ok : checkTreeNode 12 85 13 [1,10,0,3,5,0,12,7,9,4,2] [] [] t172460 = true := by
  dsimp only [t172460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194135_ok]
  decide +kernel
def t172459 : CertTree := (.conflictDup 3 6 7 10)
theorem t172459_ok : checkTreeNode 12 85 13 [1,10,0,3,5,12,0,7,9,4,2] [] [] t172459 = true := by
  decide +kernel
def t172458 : CertTree := (.conflictDup 2 4 8 11)
theorem t172458_ok : checkTreeNode 12 85 13 [1,10,12,3,5,0,0,7,9,4,2] [] [] t172458 = true := by
  decide +kernel
def t172457 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172457_ok : checkTreeNode 12 85 13 [1,10,0,3,5,0,0,7,9,4,2] [12] [] t172457 = true := by
  decide +kernel
def t172456 : CertTree := (.branch false t194132 [(2,t194133),(6,t194134)])
theorem t172456_ok : checkTreeNode 12 85 13 [1,10,0,3,5,9,0,7,12,4,2] [] [] t172456 = true := by
  dsimp only [t172456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194132_ok,t194133_ok,t194134_ok]
  decide +kernel
def t172455 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t172455_ok : checkTreeNode 12 85 13 [1,10,0,3,5,9,12,7,0,4,2] [] [] t172455 = true := by
  decide +kernel
def t172454 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172454_ok : checkTreeNode 12 85 13 [1,10,12,3,5,9,0,7,0,4,2] [] [] t172454 = true := by
  decide +kernel
def t172453 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172453_ok : checkTreeNode 12 85 13 [1,10,0,3,5,9,0,7,0,4,2] [12] [] t172453 = true := by
  decide +kernel
def t172452 : CertTree := (.branch false t194129 [(2,t194130),(5,t194131)])
theorem t172452_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,12,7,11,4,2] [] [] t172452 = true := by
  dsimp only [t172452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194129_ok,t194130_ok,t194131_ok]
  decide +kernel
def t172451 : CertTree := (.conflictDup 4 6 8 11)
theorem t172451_ok : checkTreeNode 12 85 13 [1,9,0,3,5,12,0,7,11,4,2] [] [] t172451 = true := by
  decide +kernel
def t172450 : CertTree := (.conflictDup 2 4 8 10)
theorem t172450_ok : checkTreeNode 12 85 13 [1,9,12,3,5,0,0,7,11,4,2] [] [] t172450 = true := by
  decide +kernel
def t172449 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172449_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,0,7,11,4,2] [12] [] t172449 = true := by
  decide +kernel
def t172448 : CertTree := (.conflictDup 6 8 8 11)
theorem t172448_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,11,7,12,4,2] [] [] t172448 = true := by
  decide +kernel
def t172447 : CertTree := (.branch false t194126 [(2,t194127),(8,t194128)])
theorem t172447_ok : checkTreeNode 12 85 13 [1,9,0,3,5,12,11,7,0,4,2] [] [] t172447 = true := by
  dsimp only [t172447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194126_ok,t194127_ok,t194128_ok]
  decide +kernel
def t172446 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t172446_ok : checkTreeNode 12 85 13 [1,9,12,3,5,0,11,7,0,4,2] [] [] t172446 = true := by
  decide +kernel
def t172445 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172445_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,11,7,0,4,2] [12] [] t172445 = true := by
  decide +kernel
def t172444 : CertTree := (.conflictDup 4 6 8 10)
theorem t172444_ok : checkTreeNode 12 85 13 [1,9,0,3,5,11,0,7,12,4,2] [] [] t172444 = true := by
  decide +kernel
def t172443 : CertTree := (.conflictDup 3 6 6 8)
theorem t172443_ok : checkTreeNode 12 85 13 [1,9,0,3,5,11,12,7,0,4,2] [] [] t172443 = true := by
  decide +kernel
def t172442 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172442_ok : checkTreeNode 12 85 13 [1,9,12,3,5,11,0,7,0,4,2] [] [] t172442 = true := by
  decide +kernel
def t172441 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172441_ok : checkTreeNode 12 85 13 [1,9,0,3,5,11,0,7,0,4,2] [12] [] t172441 = true := by
  decide +kernel
def t172440 : CertTree := (.advance 8 10 t194125)
theorem t172440_ok : checkTreeNode 12 85 13 [1,10,0,3,5,0,7,12,9,4,2] [] [] t172440 = true := by
  dsimp only [t172440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194125_ok]
  decide +kernel
def t172439 : CertTree := (.advance 8 10 t194124)
theorem t172439_ok : checkTreeNode 12 85 13 [1,10,0,3,5,12,7,0,9,4,2] [] [] t172439 = true := by
  dsimp only [t172439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194124_ok]
  decide +kernel
def t172438 : CertTree := (.conflictDup 2 4 8 11)
theorem t172438_ok : checkTreeNode 12 85 13 [1,10,12,3,5,0,7,0,9,4,2] [] [] t172438 = true := by
  decide +kernel
def t172437 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172437_ok : checkTreeNode 12 85 13 [1,10,0,3,5,0,7,0,9,4,2] [12] [] t172437 = true := by
  decide +kernel
def t172436 : CertTree := (.conflictDup 5 7 8 10)
theorem t172436_ok : checkTreeNode 12 85 13 [1,10,0,3,5,9,7,0,12,4,2] [] [] t172436 = true := by
  decide +kernel
def t172435 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t172435_ok : checkTreeNode 12 85 13 [1,10,0,3,5,9,7,12,0,4,2] [] [] t172435 = true := by
  decide +kernel
def t172434 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t172434_ok : checkTreeNode 12 85 13 [1,10,12,3,5,9,7,0,0,4,2] [] [] t172434 = true := by
  decide +kernel
def t172433 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172433_ok : checkTreeNode 12 85 13 [1,10,0,3,5,9,7,0,0,4,2] [12] [] t172433 = true := by
  decide +kernel
def t172432 : CertTree := (.branch false t194121 [(2,t194122),(5,t194123)])
theorem t172432_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,7,12,11,4,2] [] [] t172432 = true := by
  dsimp only [t172432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194121_ok,t194122_ok,t194123_ok]
  decide +kernel
def t172431 : CertTree := (.conflictDup 4 6 8 11)
theorem t172431_ok : checkTreeNode 12 85 13 [1,9,0,3,5,12,7,0,11,4,2] [] [] t172431 = true := by
  decide +kernel
def t172430 : CertTree := (.conflictDup 2 4 8 10)
theorem t172430_ok : checkTreeNode 12 85 13 [1,9,12,3,5,0,7,0,11,4,2] [] [] t172430 = true := by
  decide +kernel
def t172429 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172429_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,7,0,11,4,2] [12] [] t172429 = true := by
  decide +kernel
def t172428 : CertTree := (.conflictDup 6 8 8 11)
theorem t172428_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,7,11,12,4,2] [] [] t172428 = true := by
  decide +kernel
def t172427 : CertTree := (.branch false t194118 [(2,t194119),(8,t194120)])
theorem t172427_ok : checkTreeNode 12 85 13 [1,9,0,3,5,12,7,11,0,4,2] [] [] t172427 = true := by
  dsimp only [t172427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194118_ok,t194119_ok,t194120_ok]
  decide +kernel
def t172426 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t172426_ok : checkTreeNode 12 85 13 [1,9,12,3,5,0,7,11,0,4,2] [] [] t172426 = true := by
  decide +kernel
def t172425 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172425_ok : checkTreeNode 12 85 13 [1,9,0,3,5,0,7,11,0,4,2] [12] [] t172425 = true := by
  decide +kernel
def t172424 : CertTree := (.conflictDup 5 7 8 11)
theorem t172424_ok : checkTreeNode 12 85 13 [1,9,0,3,5,11,7,0,12,4,2] [] [] t172424 = true := by
  decide +kernel
def t172423 : CertTree := (.conflictDup 3 6 6 8)
theorem t172423_ok : checkTreeNode 12 85 13 [1,9,0,3,5,11,7,12,0,4,2] [] [] t172423 = true := by
  decide +kernel
def t172422 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t172422_ok : checkTreeNode 12 85 13 [1,9,12,3,5,11,7,0,0,4,2] [] [] t172422 = true := by
  decide +kernel
def t172421 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172421_ok : checkTreeNode 12 85 13 [1,9,0,3,5,11,7,0,0,4,2] [12] [] t172421 = true := by
  decide +kernel
def t172420 : CertTree := (.branch false t194114 [(2,t194115),(6,t194116),(8,t194117)])
theorem t172420_ok : checkTreeNode 12 85 13 [1,10,0,3,5,7,0,9,0,4,2] [] [] t172420 = true := by
  dsimp only [t172420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194114_ok,t194115_ok,t194116_ok,t194117_ok]
  decide +kernel
def t137974 : CertTree := (.branch false t172457 [(2,t172458),(5,t172459),(6,t172460)])
theorem t137974_ok : checkTreeNode 12 85 12 [1,10,0,3,5,0,0,7,9,4,2] [] [] t137974 = true := by
  dsimp only [t137974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172457_ok,t172458_ok,t172459_ok,t172460_ok]
  decide +kernel
def t137973 : CertTree := (.branch false t172453 [(2,t172454),(6,t172455),(8,t172456)])
theorem t137973_ok : checkTreeNode 12 85 12 [1,10,0,3,5,9,0,7,0,4,2] [] [] t137973 = true := by
  dsimp only [t137973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172453_ok,t172454_ok,t172455_ok,t172456_ok]
  decide +kernel
def t137972 : CertTree := (.branch false t172449 [(2,t172450),(5,t172451),(6,t172452)])
theorem t137972_ok : checkTreeNode 12 85 12 [1,9,0,3,5,0,0,7,11,4,2] [] [] t137972 = true := by
  dsimp only [t137972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172449_ok,t172450_ok,t172451_ok,t172452_ok]
  decide +kernel
def t137971 : CertTree := (.branch false t172445 [(2,t172446),(5,t172447),(8,t172448)])
theorem t137971_ok : checkTreeNode 12 85 12 [1,9,0,3,5,0,11,7,0,4,2] [] [] t137971 = true := by
  dsimp only [t137971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172445_ok,t172446_ok,t172447_ok,t172448_ok]
  decide +kernel
def t137970 : CertTree := (.branch false t172441 [(2,t172442),(6,t172443),(8,t172444)])
theorem t137970_ok : checkTreeNode 12 85 12 [1,9,0,3,5,11,0,7,0,4,2] [] [] t137970 = true := by
  dsimp only [t137970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172441_ok,t172442_ok,t172443_ok,t172444_ok]
  decide +kernel
def t137969 : CertTree := (.dual 9997 [(333,p 0x172d282e99062873103186),(667,p 0xb9694134473143188),(333,p 0xb9694114473143188),(667,p 0x1e318c)] [])
theorem t137969_ok : checkTreeNode 12 85 12 [1,9,11,3,5,0,0,7,0,4,2] [] [] t137969 = true := by
  decide +kernel
def t137968 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137968_ok : checkTreeNode 12 85 12 [1,9,0,3,5,0,0,7,0,4,2] [11] [] t137968 = true := by
  decide +kernel
def t137967 : CertTree := (.branch false t172437 [(2,t172438),(5,t172439),(7,t172440)])
theorem t137967_ok : checkTreeNode 12 85 12 [1,10,0,3,5,0,7,0,9,4,2] [] [] t137967 = true := by
  dsimp only [t137967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172437_ok,t172438_ok,t172439_ok,t172440_ok]
  decide +kernel
def t137966 : CertTree := (.branch false t172433 [(2,t172434),(7,t172435),(8,t172436)])
theorem t137966_ok : checkTreeNode 12 85 12 [1,10,0,3,5,9,7,0,0,4,2] [] [] t137966 = true := by
  dsimp only [t137966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172433_ok,t172434_ok,t172435_ok,t172436_ok]
  decide +kernel
def t137965 : CertTree := (.branch false t172429 [(2,t172430),(5,t172431),(7,t172432)])
theorem t137965_ok : checkTreeNode 12 85 12 [1,9,0,3,5,0,7,0,11,4,2] [] [] t137965 = true := by
  dsimp only [t137965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172429_ok,t172430_ok,t172431_ok,t172432_ok]
  decide +kernel
def t137964 : CertTree := (.branch false t172425 [(2,t172426),(5,t172427),(8,t172428)])
theorem t137964_ok : checkTreeNode 12 85 12 [1,9,0,3,5,0,7,11,0,4,2] [] [] t137964 = true := by
  dsimp only [t137964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172425_ok,t172426_ok,t172427_ok,t172428_ok]
  decide +kernel
def t137963 : CertTree := (.branch false t172421 [(2,t172422),(7,t172423),(8,t172424)])
theorem t137963_ok : checkTreeNode 12 85 12 [1,9,0,3,5,11,7,0,0,4,2] [] [] t137963 = true := by
  dsimp only [t137963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172421_ok,t172422_ok,t172423_ok,t172424_ok]
  decide +kernel
def t137962 : CertTree := (.dual 11 [(1,p 0xbae420e3c73143988),(1,p 0xbaa420e3c73143188)] [])
theorem t137962_ok : checkTreeNode 12 85 12 [1,9,11,3,5,0,7,0,0,4,2] [] [] t137962 = true := by
  decide +kernel
def t137961 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137961_ok : checkTreeNode 12 85 12 [1,9,0,3,5,0,7,0,0,4,2] [11] [] t137961 = true := by
  decide +kernel
def t137960 : CertTree := (.advance 4 6 t172420)
theorem t137960_ok : checkTreeNode 12 85 12 [1,10,0,3,5,7,0,9,0,4,2] [] [] t137960 = true := by
  dsimp only [t137960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172420_ok]
  decide +kernel
def t99459 : CertTree := (.dual 10002 [(531,p 0x99062873106962882),(439,p 0x88e62873106962882),(151,p 0x68c628631048a1082),(53,p 0x1a318a18c40a1082),(566,p 0x18c60a1082),(351,p 0xa1082)] [])
theorem t99459_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,9,10,7,4,2] [] [] t99459 = true := by
  decide +kernel
def t99458 : CertTree := (.dual 2 [(1,p 0x44841c48a1082)] [])
theorem t99458_ok : checkTreeNode 12 85 11 [1,0,0,3,5,10,9,0,7,4,2] [] [] t99458 = true := by
  decide +kernel
def t99457 : CertTree := (.conflictDup 2 4 8 11)
theorem t99457_ok : checkTreeNode 12 85 11 [1,0,10,3,5,0,9,0,7,4,2] [] [] t99457 = true := by
  decide +kernel
def t99456 : CertTree := (.conflictDup 0 2 8 10)
theorem t99456_ok : checkTreeNode 12 85 11 [1,10,0,3,5,0,9,0,7,4,2] [] [] t99456 = true := by
  decide +kernel
def t99455 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t99455_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,9,0,7,4,2] [10] [] t99455 = true := by
  decide +kernel
def t99454 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t99454_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,10,7,9,4,2] [] [] t99454 = true := by
  decide +kernel
def t99453 : CertTree := (.conflictDup 4 6 8 11)
theorem t99453_ok : checkTreeNode 12 85 11 [1,0,0,3,5,10,0,7,9,4,2] [] [] t99453 = true := by
  decide +kernel
def t99452 : CertTree := (.conflictDup 2 4 8 10)
theorem t99452_ok : checkTreeNode 12 85 11 [1,0,10,3,5,0,0,7,9,4,2] [] [] t99452 = true := by
  decide +kernel
def t99451 : CertTree := (.advance 0 2 t137974)
theorem t99451_ok : checkTreeNode 12 85 11 [1,10,0,3,5,0,0,7,9,4,2] [] [] t99451 = true := by
  dsimp only [t99451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137974_ok]
  decide +kernel
def t99450 : CertTree := (.dual 48 [(2,p 0x2e99062873106962882),(1,p 0x2688e62863105922082),(2,p 0x2288e62863104922082),(3,p 0x113c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t99450_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,0,7,9,4,2] [10] [] t99450 = true := by
  decide +kernel
def t99449 : CertTree := (.conflictDup 4 6 8 10)
theorem t99449_ok : checkTreeNode 12 85 11 [1,0,0,3,5,9,0,7,10,4,2] [] [] t99449 = true := by
  decide +kernel
def t99448 : CertTree := (.conflictDup 3 6 6 8)
theorem t99448_ok : checkTreeNode 12 85 11 [1,0,0,3,5,9,10,7,0,4,2] [] [] t99448 = true := by
  decide +kernel
def t99447 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t99447_ok : checkTreeNode 12 85 11 [1,0,10,3,5,9,0,7,0,4,2] [] [] t99447 = true := by
  decide +kernel
def t99446 : CertTree := (.advance 0 2 t137973)
theorem t99446_ok : checkTreeNode 12 85 11 [1,10,0,3,5,9,0,7,0,4,2] [] [] t99446 = true := by
  dsimp only [t99446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137973_ok]
  decide +kernel
def t99445 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t99445_ok : checkTreeNode 12 85 11 [1,0,0,3,5,9,0,7,0,4,2] [10] [] t99445 = true := by
  decide +kernel
def t99444 : CertTree := (.branch false t137968 [(2,t137969),(5,t137970),(6,t137971),(8,t137972)])
theorem t99444_ok : checkTreeNode 12 85 11 [1,9,0,3,5,0,0,7,0,4,2] [] [] t99444 = true := by
  dsimp only [t99444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137968_ok,t137969_ok,t137970_ok,t137971_ok,t137972_ok]
  decide +kernel
def t99443 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t99443_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,7,10,9,4,2] [] [] t99443 = true := by
  decide +kernel
def t99442 : CertTree := (.conflictDup 4 6 8 11)
theorem t99442_ok : checkTreeNode 12 85 11 [1,0,0,3,5,10,7,0,9,4,2] [] [] t99442 = true := by
  decide +kernel
def t99441 : CertTree := (.conflictDup 2 4 8 10)
theorem t99441_ok : checkTreeNode 12 85 11 [1,0,10,3,5,0,7,0,9,4,2] [] [] t99441 = true := by
  decide +kernel
def t99440 : CertTree := (.advance 0 2 t137967)
theorem t99440_ok : checkTreeNode 12 85 11 [1,10,0,3,5,0,7,0,9,4,2] [] [] t99440 = true := by
  dsimp only [t99440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137967_ok]
  decide +kernel
def t99439 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t99439_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,7,0,9,4,2] [10] [] t99439 = true := by
  decide +kernel
def t99438 : CertTree := (.conflictDup 5 7 8 11)
theorem t99438_ok : checkTreeNode 12 85 11 [1,0,0,3,5,9,7,0,10,4,2] [] [] t99438 = true := by
  decide +kernel
def t99437 : CertTree := (.conflictDup 3 6 6 8)
theorem t99437_ok : checkTreeNode 12 85 11 [1,0,0,3,5,9,7,10,0,4,2] [] [] t99437 = true := by
  decide +kernel
def t99436 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t99436_ok : checkTreeNode 12 85 11 [1,0,10,3,5,9,7,0,0,4,2] [] [] t99436 = true := by
  decide +kernel
def t99435 : CertTree := (.advance 0 2 t137966)
theorem t99435_ok : checkTreeNode 12 85 11 [1,10,0,3,5,9,7,0,0,4,2] [] [] t99435 = true := by
  dsimp only [t99435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137966_ok]
  decide +kernel
def t99434 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t99434_ok : checkTreeNode 12 85 11 [1,0,0,3,5,9,7,0,0,4,2] [10] [] t99434 = true := by
  decide +kernel
def t99433 : CertTree := (.branch false t137961 [(2,t137962),(5,t137963),(7,t137964),(8,t137965)])
theorem t99433_ok : checkTreeNode 12 85 11 [1,9,0,3,5,0,7,0,0,4,2] [] [] t99433 = true := by
  dsimp only [t99433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137961_ok,t137962_ok,t137963_ok,t137964_ok,t137965_ok]
  decide +kernel
def t99432 : CertTree := (.dual 9998 [(714,p 0x1724e61072873906962882),(1429,p 0x739c48a1082),(714,p 0x1ce70a1082)] [])
theorem t99432_ok : checkTreeNode 12 85 11 [1,0,0,3,5,7,0,9,10,4,2] [] [] t99432 = true := by
  decide +kernel
def t99431 : CertTree := (.dual 10002 [(531,p 0x172d281693894986962882),(439,p 0xb96940949c6962882),(151,p 0x5ca4a048a1082),(19,p 0x1725280a1082),(15,p 0x1525280a1082),(370,p 0x29290a1082),(566,p 0xa1082)] [])
theorem t99431_ok : checkTreeNode 12 85 11 [1,0,0,3,5,7,10,9,0,4,2] [] [] t99431 = true := by
  decide +kernel
def t99430 : CertTree := (.dual 10002 [(531,p 0x2e5a505c939841ca1ce4162882),(439,p 0x2e5a504c839839ca1ce4162882),(151,p 0x2e52501ce70a1082),(19,p 0x2e4a501ce70a1082),(15,p 0x2a4a501ce70a1082),(370,p 0x52521ce70a1082),(532,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t99430_ok : checkTreeNode 12 85 11 [1,0,10,3,5,7,0,9,0,4,2] [] [] t99430 = true := by
  decide +kernel
def t99429 : CertTree := (.advance 0 2 t137960)
theorem t99429_ok : checkTreeNode 12 85 11 [1,10,0,3,5,7,0,9,0,4,2] [] [] t99429 = true := by
  dsimp only [t99429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137960_ok]
  decide +kernel
def t99428 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t99428_ok : checkTreeNode 12 85 11 [1,0,0,3,5,7,0,9,0,4,2] [10] [] t99428 = true := by
  decide +kernel
def t61542 : CertTree := (.dual 10003 [(326,p 0x2e99062873106962882),(544,p 0x2e88e62873106962882),(434,p 0x1e68c628631058a1082),(1087,p 0xf18c60a1082)] [])
theorem t61542_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,0,9,7,4,2] [] [] t61542 = true := by
  decide +kernel
def t61541 : CertTree := (.branch false t99455 [(1,t99456),(2,t99457),(5,t99458),(7,t99459)])
theorem t61541_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,9,0,7,4,2] [] [] t61541 = true := by
  dsimp only [t61541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99455_ok,t99456_ok,t99457_ok,t99458_ok,t99459_ok]
  decide +kernel
def t61540 : CertTree := (.dual 2 [(1,p 0x113c739848a1082)] [])
theorem t61540_ok : checkTreeNode 12 85 10 [1,0,0,3,5,9,0,0,7,4,2] [] [] t61540 = true := by
  decide +kernel
def t61539 : CertTree := (.dual 10001 [(1667,p 0x2e89e398a18c40e1882),(1666,p 0x44f18c60a1082)] [])
theorem t61539_ok : checkTreeNode 12 85 10 [1,0,9,3,5,0,0,0,7,4,2] [] [] t61539 = true := by
  decide +kernel
def t61538 : CertTree := (.dual 9999 [(714,p 0x5d13c7314398834518828c2),(1429,p 0x113c631820c6),(3571,p 0x89e318c),(1429,p 0x2239ce)] [])
theorem t61538_ok : checkTreeNode 12 85 10 [1,9,0,3,5,0,0,0,7,4,2] [] [] t61538 = true := by
  decide +kernel
def t61537 : CertTree := (.dual 48 [(2,p 0xbae99062873106962882),(1,p 0xba688e62863105922082),(2,p 0xba288e62863104922082),(3,p 0x4513c631438e1882),(1,p 0x44f18c60a1082)] [])
theorem t61537_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,0,0,7,4,2] [9] [] t61537 = true := by
  decide +kernel
def t61536 : CertTree := (.branch false t99450 [(1,t99451),(2,t99452),(5,t99453),(6,t99454)])
theorem t61536_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,0,7,9,4,2] [] [] t61536 = true := by
  dsimp only [t61536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99450_ok,t99451_ok,t99452_ok,t99453_ok,t99454_ok]
  decide +kernel
def t61535 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t61535_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,9,7,0,4,2] [] [] t61535 = true := by
  decide +kernel
def t61534 : CertTree := (.branch false t99445 [(1,t99446),(2,t99447),(6,t99448),(8,t99449)])
theorem t61534_ok : checkTreeNode 12 85 10 [1,0,0,3,5,9,0,7,0,4,2] [] [] t61534 = true := by
  dsimp only [t61534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99445_ok,t99446_ok,t99447_ok,t99448_ok,t99449_ok]
  decide +kernel
def t61533 : CertTree := (.dual 10001 [(278,p 0xb9694174c8314398818c3162882),(555,p 0xb969413447314318818c3162882),(556,p 0x5cb4a08a2398a18c4122082)] [])
theorem t61533_ok : checkTreeNode 12 85 10 [1,0,9,3,5,0,0,7,0,4,2] [] [] t61533 = true := by
  decide +kernel
def t61532 : CertTree := (.advance 0 2 t99444)
theorem t61532_ok : checkTreeNode 12 85 10 [1,9,0,3,5,0,0,7,0,4,2] [] [] t61532 = true := by
  dsimp only [t61532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99444_ok]
  decide +kernel
def t61531 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t61531_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,0,7,0,4,2] [9] [] t61531 = true := by
  decide +kernel
def t61530 : CertTree := (.branch false t99439 [(1,t99440),(2,t99441),(5,t99442),(7,t99443)])
theorem t61530_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,7,0,9,4,2] [] [] t61530 = true := by
  dsimp only [t61530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99439_ok,t99440_ok,t99441_ok,t99442_ok,t99443_ok]
  decide +kernel
def t61529 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t61529_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,7,9,0,4,2] [] [] t61529 = true := by
  decide +kernel
def t61528 : CertTree := (.branch false t99434 [(1,t99435),(2,t99436),(7,t99437),(8,t99438)])
theorem t61528_ok : checkTreeNode 12 85 10 [1,0,0,3,5,9,7,0,0,4,2] [] [] t61528 = true := by
  dsimp only [t61528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99434_ok,t99435_ok,t99436_ok,t99437_ok,t99438_ok]
  decide +kernel
def t61527 : CertTree := (.dual 10002 [(385,p 0xbae5a0e4c8314398818c3162882),(769,p 0xbae520e3c7314398818c3162882),(384,p 0x421018c60a1082)] [])
theorem t61527_ok : checkTreeNode 12 85 10 [1,0,9,3,5,0,7,0,0,4,2] [] [] t61527 = true := by
  decide +kernel
def t61526 : CertTree := (.advance 0 2 t99433)
theorem t61526_ok : checkTreeNode 12 85 10 [1,9,0,3,5,0,7,0,0,4,2] [] [] t61526 = true := by
  dsimp only [t61526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99433_ok]
  decide +kernel
def t61525 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t61525_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,7,0,0,4,2] [9] [] t61525 = true := by
  decide +kernel
def t61524 : CertTree := (.conflictDup 3 6 8 11)
theorem t61524_ok : checkTreeNode 12 85 10 [1,0,0,3,5,7,0,0,9,4,2] [] [] t61524 = true := by
  decide +kernel
def t61523 : CertTree := (.branch false t99428 [(1,t99429),(2,t99430),(6,t99431),(8,t99432)])
theorem t61523_ok : checkTreeNode 12 85 10 [1,0,0,3,5,7,0,9,0,4,2] [] [] t61523 = true := by
  dsimp only [t61523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99428_ok,t99429_ok,t99430_ok,t99431_ok,t99432_ok]
  decide +kernel
def t61522 : CertTree := (.dual 9998 [(714,p 0xbae5a0e250610828841079a3082),(357,p 0x5c842048a1082),(893,p 0x1521080a1082),(179,p 0x21080a1082)] [])
theorem t61522_ok : checkTreeNode 12 85 10 [1,0,0,3,5,7,9,0,0,4,2] [] [] t61522 = true := by
  decide +kernel
def t61521 : CertTree := (.conflictDup 2 4 4 6)
theorem t61521_ok : checkTreeNode 12 85 10 [1,0,9,3,5,7,0,0,0,4,2] [] [] t61521 = true := by
  decide +kernel
def t61520 : CertTree := (.dual 1 [(1,p 0x1344739c18c6)] [])
theorem t61520_ok : checkTreeNode 12 85 10 [1,9,0,3,5,7,0,0,0,4,2] [] [] t61520 = true := by
  decide +kernel
def t61519 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t61519_ok : checkTreeNode 12 85 10 [1,0,0,3,5,7,0,0,0,4,2] [9] [] t61519 = true := by
  decide +kernel
def t32678 : CertTree := (.branch false t61537 [(1,t61538),(2,t61539),(5,t61540),(6,t61541),(7,t61542)])
theorem t32678_ok : checkTreeNode 12 85 9 [1,0,0,3,5,0,0,0,7,4,2] [] [] t32678 = true := by
  dsimp only [t32678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61537_ok,t61538_ok,t61539_ok,t61540_ok,t61541_ok,t61542_ok]
  decide +kernel
def t32677 : CertTree := (.branch false t61531 [(1,t61532),(2,t61533),(5,t61534),(6,t61535),(8,t61536)])
theorem t32677_ok : checkTreeNode 12 85 9 [1,0,0,3,5,0,0,7,0,4,2] [] [] t32677 = true := by
  dsimp only [t32677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61531_ok,t61532_ok,t61533_ok,t61534_ok,t61535_ok,t61536_ok]
  decide +kernel
def t32676 : CertTree := (.branch false t61525 [(1,t61526),(2,t61527),(5,t61528),(7,t61529),(8,t61530)])
theorem t32676_ok : checkTreeNode 12 85 9 [1,0,0,3,5,0,7,0,0,4,2] [] [] t32676 = true := by
  dsimp only [t32676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61525_ok,t61526_ok,t61527_ok,t61528_ok,t61529_ok,t61530_ok]
  decide +kernel
def t32675 : CertTree := (.branch false t61519 [(1,t61520),(2,t61521),(6,t61522),(7,t61523),(8,t61524)])
theorem t32675_ok : checkTreeNode 12 85 9 [1,0,0,3,5,7,0,0,0,4,2] [] [] t32675 = true := by
  dsimp only [t32675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61519_ok,t61520_ok,t61521_ok,t61522_ok,t61523_ok,t61524_ok]
  decide +kernel
def t16409 : CertTree := (.advance 3 5 t32678)
theorem t16409_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,0,0,7,4,2] [] [] t16409 = true := by
  dsimp only [t16409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32678_ok]
  decide +kernel
def t16408 : CertTree := (.advance 3 5 t32677)
theorem t16408_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,0,7,0,4,2] [] [] t16408 = true := by
  dsimp only [t16408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32677_ok]
  decide +kernel
def t16407 : CertTree := (.advance 3 5 t32676)
theorem t16407_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,7,0,0,4,2] [] [] t16407 = true := by
  dsimp only [t16407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32676_ok]
  decide +kernel
def t16406 : CertTree := (.advance 3 5 t32675)
theorem t16406_ok : checkTreeNode 12 85 8 [1,0,0,3,5,7,0,0,0,4,2] [] [] t16406 = true := by
  dsimp only [t16406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32675_ok]
  decide +kernel
def t16405 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t16405_ok : checkTreeNode 12 85 8 [1,0,7,3,5,0,0,0,0,4,2] [] [] t16405 = true := by
  decide +kernel
def t16404 : CertTree := (.conflictDup 0 2 3 5)
theorem t16404_ok : checkTreeNode 12 85 8 [1,7,0,3,5,0,0,0,0,4,2] [] [] t16404 = true := by
  decide +kernel
def t16403 : CertTree := (.dual 48 [(2,p 0x2ebae99062873106962882),(1,p 0x2eba688e62863105922082),(2,p 0x2eba288e62863104922082),(3,p 0x174513c631438e1882),(1,p 0x44f18c60a1082)] [])
theorem t16403_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,0,0,0,4,2] [7] [] t16403 = true := by
  decide +kernel
def t7613 : CertTree := (.branch false t16403 [(1,t16404),(2,t16405),(5,t16406),(6,t16407),(7,t16408),(8,t16409)])
theorem t7613_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,0,0,0,4,2] [] [] t7613 = true := by
  dsimp only [t7613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16403_ok,t16404_ok,t16405_ok,t16406_ok,t16407_ok,t16408_ok,t16409_ok]
  decide +kernel
def t2948 : CertTree := (.advance 9 11 t7613)
theorem t2948_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,0,0,0,4,2] [] [] t2948 = true := by
  dsimp only [t2948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7613_ok]
  decide +kernel
end Pure12L85
