import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203141 : CertTree := (.conflictDup 4 7 8 11)
theorem t203141_ok : checkTreeNode 12 85 15 [1,3,0,10,12,6,5,8,14,2,7] [] [] t203141 = true := by
  decide +kernel
def t203140 : CertTree := (.conflictDup 0 3 4 6)
theorem t203140_ok : checkTreeNode 12 85 15 [1,3,14,10,12,6,5,8,0,2,7] [] [] t203140 = true := by
  decide +kernel
def t203139 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203139_ok : checkTreeNode 12 85 15 [1,3,0,10,12,6,5,8,0,2,7] [14] [] t203139 = true := by
  decide +kernel
def t203138 : CertTree := (.conflictDup 6 8 8 11)
theorem t203138_ok : checkTreeNode 12 85 15 [1,3,13,8,0,6,5,14,10,2,7] [] [] t203138 = true := by
  decide +kernel
def t203137 : CertTree := (.conflictDup 0 4 4 7)
theorem t203137_ok : checkTreeNode 12 85 15 [1,3,13,8,14,6,5,0,10,2,7] [] [] t203137 = true := by
  decide +kernel
def t203136 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203136_ok : checkTreeNode 12 85 15 [1,3,13,8,0,6,5,0,10,2,7] [14] [] t203136 = true := by
  decide +kernel
def t203135 : CertTree := (.conflictDup 2 4 8 11)
theorem t203135_ok : checkTreeNode 12 85 15 [1,3,14,8,10,6,5,12,13,2,7] [] [] t203135 = true := by
  decide +kernel
def t203134 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203134_ok : checkTreeNode 12 85 15 [1,3,0,8,10,6,5,12,13,2,7] [14] [] t203134 = true := by
  decide +kernel
def t190227 : CertTree := (.branch false t203139 [(2,t203140),(8,t203141)])
theorem t190227_ok : checkTreeNode 12 85 14 [1,3,0,10,12,6,5,8,0,2,7] [] [] t190227 = true := by
  dsimp only [t190227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203139_ok,t203140_ok,t203141_ok]
  decide +kernel
def t190226 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t190226_ok : checkTreeNode 12 85 14 [1,3,0,8,0,6,5,13,10,2,7] [] [] t190226 = true := by
  decide +kernel
def t190225 : CertTree := (.conflictDup 4 6 8 11)
theorem t190225_ok : checkTreeNode 12 85 14 [1,3,0,8,13,6,5,0,10,2,7] [] [] t190225 = true := by
  decide +kernel
def t190224 : CertTree := (.branch false t203136 [(4,t203137),(7,t203138)])
theorem t190224_ok : checkTreeNode 12 85 14 [1,3,13,8,0,6,5,0,10,2,7] [] [] t190224 = true := by
  dsimp only [t190224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203136_ok,t203137_ok,t203138_ok]
  decide +kernel
def t190223 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190223_ok : checkTreeNode 12 85 14 [1,3,0,8,0,6,5,0,10,2,7] [13] [] t190223 = true := by
  decide +kernel
def t190222 : CertTree := (.conflictDup 6 8 8 10)
theorem t190222_ok : checkTreeNode 12 85 14 [1,3,0,8,12,6,5,10,13,2,7] [] [] t190222 = true := by
  decide +kernel
def t190221 : CertTree := (.conflictDup 2 4 5 8)
theorem t190221_ok : checkTreeNode 12 85 14 [1,3,13,8,12,6,5,10,0,2,7] [] [] t190221 = true := by
  decide +kernel
def t190220 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190220_ok : checkTreeNode 12 85 14 [1,3,0,8,12,6,5,10,0,2,7] [13] [] t190220 = true := by
  decide +kernel
def t190219 : CertTree := (.branch false t203134 [(2,t203135)])
theorem t190219_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,5,12,13,2,7] [] [] t190219 = true := by
  dsimp only [t190219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203134_ok,t203135_ok]
  decide +kernel
def t190218 : CertTree := (.conflictDup 0 3 6 8)
theorem t190218_ok : checkTreeNode 12 85 14 [1,3,13,8,10,6,5,12,0,2,7] [] [] t190218 = true := by
  decide +kernel
def t190217 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190217_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,5,12,0,2,7] [13] [] t190217 = true := by
  decide +kernel
def t164485 : CertTree := (.conflictDup 1 3 8 10)
theorem t164485_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,5,12,2,7] [] [] t164485 = true := by
  decide +kernel
def t164484 : CertTree := (.conflictDup 2 4 5 8)
theorem t164484_ok : checkTreeNode 12 85 13 [1,3,11,12,6,10,8,5,0,2,7] [] [] t164484 = true := by
  decide +kernel
def t164483 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164483_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,5,0,2,7] [12] [] t164483 = true := by
  decide +kernel
def t164482 : CertTree := (.conflictDup 4 6 8 10)
theorem t164482_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,5,12,2,7] [] [] t164482 = true := by
  decide +kernel
def t164481 : CertTree := (.conflictDup 1 3 6 8)
theorem t164481_ok : checkTreeNode 12 85 13 [1,3,12,11,6,8,10,5,0,2,7] [] [] t164481 = true := by
  decide +kernel
def t164480 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164480_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,5,0,2,7] [12] [] t164480 = true := by
  decide +kernel
def t164479 : CertTree := (.conflictDup 4 6 7 10)
theorem t164479_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,5,12,2,7] [] [] t164479 = true := by
  decide +kernel
def t164478 : CertTree := (.conflictDup 1 3 6 8)
theorem t164478_ok : checkTreeNode 12 85 13 [1,3,12,6,11,8,10,5,0,2,7] [] [] t164478 = true := by
  decide +kernel
def t164477 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164477_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,5,0,2,7] [12] [] t164477 = true := by
  decide +kernel
def t164429 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164429_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,5,8,12,2,7] [] [] t164429 = true := by
  decide +kernel
def t164428 : CertTree := (.advance 6 8 t190227)
theorem t164428_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,5,8,0,2,7] [] [] t164428 = true := by
  dsimp only [t164428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190227_ok]
  decide +kernel
def t164427 : CertTree := (.dual 2 [(1,p 0xa4a4314a)] [])
theorem t164427_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,5,8,0,2,7] [] [] t164427 = true := by
  decide +kernel
def t164426 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t164426_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,5,8,0,2,7] [12] [] t164426 = true := by
  decide +kernel
def t164425 : CertTree := (.branch false t190223 [(2,t190224),(4,t190225),(7,t190226)])
theorem t164425_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,5,0,10,2,7] [] [] t164425 = true := by
  dsimp only [t164425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190223_ok,t190224_ok,t190225_ok,t190226_ok]
  decide +kernel
def t164424 : CertTree := (.conflictDup 5 8 8 11)
theorem t164424_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,5,10,12,2,7] [] [] t164424 = true := by
  decide +kernel
def t164423 : CertTree := (.branch false t190220 [(2,t190221),(8,t190222)])
theorem t164423_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,5,10,0,2,7] [] [] t164423 = true := by
  dsimp only [t164423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190220_ok,t190221_ok,t190222_ok]
  decide +kernel
def t164422 : CertTree := (.conflictDup 1 3 6 8)
theorem t164422_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,5,10,0,2,7] [] [] t164422 = true := by
  decide +kernel
def t164421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t164421_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,5,10,0,2,7] [12] [] t164421 = true := by
  decide +kernel
def t164420 : CertTree := (.conflictDup 4 7 8 11)
theorem t164420_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,5,0,12,2,7] [] [] t164420 = true := by
  decide +kernel
def t164419 : CertTree := (.branch false t190217 [(2,t190218),(8,t190219)])
theorem t164419_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,5,12,0,2,7] [] [] t164419 = true := by
  dsimp only [t164419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190217_ok,t190218_ok,t190219_ok]
  decide +kernel
def t164418 : CertTree := (.conflictDup 0 3 4 6)
theorem t164418_ok : checkTreeNode 12 85 13 [1,3,12,8,10,6,5,0,0,2,7] [] [] t164418 = true := by
  decide +kernel
def t164417 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t164417_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,5,0,0,2,7] [12] [] t164417 = true := by
  decide +kernel
def t127430 : CertTree := (.conflictDup 6 8 8 10)
theorem t127430_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,5,11,2,7] [] [] t127430 = true := by
  decide +kernel
def t127429 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e2c518828c2),(417,p 0x5cb4a0524e24418820c2)] [])
theorem t127429_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,8,5,0,2,7] [] [] t127429 = true := by
  decide +kernel
def t127428 : CertTree := (.branch false t164483 [(3,t164484),(8,t164485)])
theorem t127428_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,8,5,0,2,7] [] [] t127428 = true := by
  dsimp only [t127428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164483_ok,t164484_ok,t164485_ok]
  decide +kernel
def t127427 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127427_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,5,0,2,7] [11] [] t127427 = true := by
  decide +kernel
def t127426 : CertTree := (.conflictDup 5 7 7 10)
theorem t127426_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,5,11,2,7] [] [] t127426 = true := by
  decide +kernel
def t127425 : CertTree := (.branch false t164480 [(2,t164481),(8,t164482)])
theorem t127425_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,10,5,0,2,7] [] [] t127425 = true := by
  dsimp only [t127425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164480_ok,t164481_ok,t164482_ok]
  decide +kernel
def t127424 : CertTree := (.conflictDup 0 3 6 8)
theorem t127424_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,10,5,0,2,7] [] [] t127424 = true := by
  decide +kernel
def t127423 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127423_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,5,0,2,7] [11] [] t127423 = true := by
  decide +kernel
def t127422 : CertTree := (.conflictDup 3 5 7 9)
theorem t127422_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,5,11,2,7] [] [] t127422 = true := by
  decide +kernel
def t127421 : CertTree := (.conflictDup 3 5 6 8)
theorem t127421_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,11,5,0,2,7] [] [] t127421 = true := by
  decide +kernel
def t127420 : CertTree := (.conflictDup 1 3 4 6)
theorem t127420_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,0,5,0,2,7] [] [] t127420 = true := by
  decide +kernel
def t127419 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127419_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,5,0,2,7] [11] [] t127419 = true := by
  decide +kernel
def t127418 : CertTree := (.conflictDup 4 6 7 9)
theorem t127418_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,5,11,2,7] [] [] t127418 = true := by
  decide +kernel
def t127417 : CertTree := (.conflictDup 4 6 6 8)
theorem t127417_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,11,5,0,2,7] [] [] t127417 = true := by
  decide +kernel
def t127416 : CertTree := (.conflictDup 1 3 3 5)
theorem t127416_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,0,5,0,2,7] [] [] t127416 = true := by
  decide +kernel
def t127415 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127415_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,5,0,2,7] [11] [] t127415 = true := by
  decide +kernel
def t127414 : CertTree := (.conflictDup 5 7 7 10)
theorem t127414_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,5,11,2,7] [] [] t127414 = true := by
  decide +kernel
def t127413 : CertTree := (.branch false t164477 [(2,t164478),(8,t164479)])
theorem t127413_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,10,5,0,2,7] [] [] t127413 = true := by
  dsimp only [t127413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164477_ok,t164478_ok,t164479_ok]
  decide +kernel
def t127412 : CertTree := (.conflictDup 0 3 6 8)
theorem t127412_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,10,5,0,2,7] [] [] t127412 = true := by
  decide +kernel
def t127411 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127411_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,5,0,2,7] [11] [] t127411 = true := by
  decide +kernel
def t127410 : CertTree := (.conflictDup 4 6 7 10)
theorem t127410_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,5,11,2,7] [] [] t127410 = true := by
  decide +kernel
def t127409 : CertTree := (.conflictDup 3 5 6 8)
theorem t127409_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,11,5,0,2,7] [] [] t127409 = true := by
  decide +kernel
def t127408 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t127408_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,0,5,0,2,7] [] [] t127408 = true := by
  decide +kernel
def t127407 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127407_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,5,0,2,7] [11] [] t127407 = true := by
  decide +kernel
def t127289 : CertTree := (.branch false t164426 [(2,t164427),(4,t164428),(8,t164429)])
theorem t127289_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,5,8,0,2,7] [] [] t127289 = true := by
  dsimp only [t127289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164426_ok,t164427_ok,t164428_ok,t164429_ok]
  decide +kernel
def t127288 : CertTree := (.advance 8 10 t164425)
theorem t127288_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,5,0,10,2,7] [] [] t127288 = true := by
  dsimp only [t127288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164425_ok]
  decide +kernel
def t127287 : CertTree := (.branch false t164421 [(2,t164422),(4,t164423),(8,t164424)])
theorem t127287_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,5,10,0,2,7] [] [] t127287 = true := by
  dsimp only [t127287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164421_ok,t164422_ok,t164423_ok,t164424_ok]
  decide +kernel
def t127286 : CertTree := (.branch false t164417 [(2,t164418),(7,t164419),(8,t164420)])
theorem t127286_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,5,0,0,2,7] [] [] t127286 = true := by
  dsimp only [t127286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164417_ok,t164418_ok,t164419_ok,t164420_ok]
  decide +kernel
def t90400 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90400_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,5,10,2,7] [] [] t90400 = true := by
  decide +kernel
def t90399 : CertTree := (.branch false t127427 [(2,t127428),(3,t127429),(8,t127430)])
theorem t90399_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,5,0,2,7] [] [] t90399 = true := by
  dsimp only [t90399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127427_ok,t127428_ok,t127429_ok,t127430_ok]
  decide +kernel
def t90398 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t90398_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,5,0,2,7] [] [] t90398 = true := by
  decide +kernel
def t90397 : CertTree := (.conflictDup 1 3 6 8)
theorem t90397_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,5,0,2,7] [] [] t90397 = true := by
  decide +kernel
def t90396 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90396_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,5,0,2,7] [10] [] t90396 = true := by
  decide +kernel
def t90395 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t90395_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,5,10,2,7] [] [] t90395 = true := by
  decide +kernel
def t90394 : CertTree := (.branch false t127423 [(2,t127424),(3,t127425),(8,t127426)])
theorem t90394_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,10,5,0,2,7] [] [] t90394 = true := by
  dsimp only [t90394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127423_ok,t127424_ok,t127425_ok,t127426_ok]
  decide +kernel
def t90393 : CertTree := (.branch false t127419 [(2,t127420),(6,t127421),(8,t127422)])
theorem t90393_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,0,5,0,2,7] [] [] t90393 = true := by
  dsimp only [t90393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127419_ok,t127420_ok,t127421_ok,t127422_ok]
  decide +kernel
def t90392 : CertTree := (.conflictDup 0 3 4 6)
theorem t90392_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,0,5,0,2,7] [] [] t90392 = true := by
  decide +kernel
def t90391 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90391_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,5,0,2,7] [10] [] t90391 = true := by
  decide +kernel
def t90390 : CertTree := (.dual 16 [(1,p 0x1544831431882c518828c2),(1,p 0x11346314318824318818c2),(3,p 0x1134631418c6)] [])
theorem t90390_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,5,10,2,7] [] [] t90390 = true := by
  decide +kernel
def t90389 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t90389_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,10,5,0,2,7] [] [] t90389 = true := by
  decide +kernel
def t90388 : CertTree := (.branch false t127415 [(2,t127416),(6,t127417),(8,t127418)])
theorem t90388_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,0,5,0,2,7] [] [] t90388 = true := by
  dsimp only [t90388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127415_ok,t127416_ok,t127417_ok,t127418_ok]
  decide +kernel
def t90387 : CertTree := (.conflictDup 0 3 3 5)
theorem t90387_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,0,5,0,2,7] [] [] t90387 = true := by
  decide +kernel
def t90386 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90386_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,5,0,2,7] [10] [] t90386 = true := by
  decide +kernel
def t90385 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t90385_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,5,10,2,7] [] [] t90385 = true := by
  decide +kernel
def t90384 : CertTree := (.branch false t127411 [(2,t127412),(4,t127413),(8,t127414)])
theorem t90384_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,5,0,2,7] [] [] t90384 = true := by
  dsimp only [t90384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127411_ok,t127412_ok,t127413_ok,t127414_ok]
  decide +kernel
def t90383 : CertTree := (.branch false t127407 [(2,t127408),(6,t127409),(8,t127410)])
theorem t90383_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,5,0,2,7] [] [] t90383 = true := by
  dsimp only [t90383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127407_ok,t127408_ok,t127409_ok,t127410_ok]
  decide +kernel
def t90382 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t90382_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,5,0,2,7] [] [] t90382 = true := by
  decide +kernel
def t90381 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90381_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,5,0,2,7] [10] [] t90381 = true := by
  decide +kernel
def t90305 : CertTree := (.conflictDup 5 8 8 11)
theorem t90305_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,5,8,10,2,7] [] [] t90305 = true := by
  decide +kernel
def t90304 : CertTree := (.dual 10001 [(323,p 0x5cb4a05a4e2d261492913c618830c2),(322,p 0x2e5a502d2714930f2c518828c2),(968,p 0x14948b1c318818c2)] [])
theorem t90304_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,5,8,0,2,7] [] [] t90304 = true := by
  decide +kernel
def t90303 : CertTree := (.advance 5 7 t127289)
theorem t90303_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,5,8,0,2,7] [] [] t90303 = true := by
  dsimp only [t90303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127289_ok]
  decide +kernel
def t90302 : CertTree := (.conflictDup 1 3 6 8)
theorem t90302_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,5,8,0,2,7] [] [] t90302 = true := by
  decide +kernel
def t90301 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90301_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,5,8,0,2,7] [10] [] t90301 = true := by
  decide +kernel
def t90300 : CertTree := (.conflictDup 4 7 8 11)
theorem t90300_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,5,0,10,2,7] [] [] t90300 = true := by
  decide +kernel
def t90299 : CertTree := (.dual 10001 [(323,p 0x5cb4a05a4e2d261492913c618830c2),(322,p 0x2e5a502d2714930f2c518828c2),(968,p 0x14948b1c318818c2)] [])
theorem t90299_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,5,10,0,2,7] [] [] t90299 = true := by
  decide +kernel
def t90298 : CertTree := (.dual 10002 [(513,p 0x5d72d0716830a41442083c718838c2),(769,p 0xba2420e1c318818c2),(256,p 0x2a4210)] [])
theorem t90298_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,5,0,0,2,7] [] [] t90298 = true := by
  decide +kernel
def t90297 : CertTree := (.conflictDup 0 3 4 6)
theorem t90297_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,5,0,0,2,7] [] [] t90297 = true := by
  decide +kernel
def t90296 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90296_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,5,0,0,2,7] [10] [] t90296 = true := by
  decide +kernel
def t90295 : CertTree := (.advance 5 7 t127288)
theorem t90295_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,5,0,10,2,7] [] [] t90295 = true := by
  dsimp only [t90295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127288_ok]
  decide +kernel
def t90294 : CertTree := (.advance 5 7 t127287)
theorem t90294_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,5,10,0,2,7] [] [] t90294 = true := by
  dsimp only [t90294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127287_ok]
  decide +kernel
def t90293 : CertTree := (.advance 5 7 t127286)
theorem t90293_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,5,0,0,2,7] [] [] t90293 = true := by
  dsimp only [t90293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127286_ok]
  decide +kernel
def t90292 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t90292_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,5,0,0,2,7] [] [] t90292 = true := by
  decide +kernel
def t90291 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90291_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,5,0,0,2,7] [10] [] t90291 = true := by
  decide +kernel
def t54399 : CertTree := (.branch false t90396 [(2,t90397),(3,t90398),(5,t90399),(8,t90400)])
theorem t54399_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,5,0,2,7] [] [] t54399 = true := by
  dsimp only [t54399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90396_ok,t90397_ok,t90398_ok,t90399_ok,t90400_ok]
  decide +kernel
def t54398 : CertTree := (.branch false t90391 [(2,t90392),(3,t90393),(6,t90394),(8,t90395)])
theorem t54398_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,5,0,2,7] [] [] t54398 = true := by
  dsimp only [t54398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90391_ok,t90392_ok,t90393_ok,t90394_ok,t90395_ok]
  decide +kernel
def t54397 : CertTree := (.branch false t90386 [(2,t90387),(5,t90388),(6,t90389),(8,t90390)])
theorem t54397_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,5,0,2,7] [] [] t54397 = true := by
  dsimp only [t54397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90386_ok,t90387_ok,t90388_ok,t90389_ok,t90390_ok]
  decide +kernel
def t54396 : CertTree := (.branch false t90381 [(2,t90382),(4,t90383),(6,t90384),(8,t90385)])
theorem t54396_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,5,0,2,7] [] [] t54396 = true := by
  dsimp only [t54396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90381_ok,t90382_ok,t90383_ok,t90384_ok,t90385_ok]
  decide +kernel
def t54371 : CertTree := (.branch false t90301 [(2,t90302),(3,t90303),(4,t90304),(8,t90305)])
theorem t54371_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,5,8,0,2,7] [] [] t54371 = true := by
  dsimp only [t54371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90301_ok,t90302_ok,t90303_ok,t90304_ok,t90305_ok]
  decide +kernel
def t54370 : CertTree := (.branch false t90296 [(2,t90297),(3,t90298),(7,t90299),(8,t90300)])
theorem t54370_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,0,0,2,7] [] [] t54370 = true := by
  dsimp only [t54370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90296_ok,t90297_ok,t90298_ok,t90299_ok,t90300_ok]
  decide +kernel
def t54369 : CertTree := (.branch false t90291 [(2,t90292),(4,t90293),(7,t90294),(8,t90295)])
theorem t54369_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,0,0,2,7] [] [] t54369 = true := by
  dsimp only [t54369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90291_ok,t90292_ok,t90293_ok,t90294_ok,t90295_ok]
  decide +kernel
def t29030 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29030_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,5,8,2,7] [] [] t29030 = true := by
  decide +kernel
def t29029 : CertTree := (.advance 9 11 t54399)
theorem t29029_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,5,0,2,7] [] [] t29029 = true := by
  dsimp only [t29029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54399_ok]
  decide +kernel
def t29028 : CertTree := (.advance 9 11 t54398)
theorem t29028_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,5,0,2,7] [] [] t29028 = true := by
  dsimp only [t29028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54398_ok]
  decide +kernel
def t29027 : CertTree := (.advance 9 11 t54397)
theorem t29027_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,5,0,2,7] [] [] t29027 = true := by
  dsimp only [t29027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54397_ok]
  decide +kernel
def t29026 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x94a479a318a)] [])
theorem t29026_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,5,0,2,7] [] [] t29026 = true := by
  decide +kernel
def t29025 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29025_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,5,0,2,7] [8] [] t29025 = true := by
  decide +kernel
def t29024 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t29024_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,5,8,2,7] [] [] t29024 = true := by
  decide +kernel
def t29023 : CertTree := (.dual 16 [(1,p 0xb96940a49c8a239482c518828c2),(1,p 0xb96940a49c89e31482c418820c2),(2,p 0x318c)] [])
theorem t29023_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,5,0,2,7] [] [] t29023 = true := by
  decide +kernel
def t29022 : CertTree := (.advance 9 11 t54396)
theorem t29022_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,5,0,2,7] [] [] t29022 = true := by
  dsimp only [t29022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54396_ok]
  decide +kernel
def t29021 : CertTree := (.dual 16 [(1,p 0xb96941544831439882c518828c2),(1,p 0xb96941544731431882c418820c2),(2,p 0x318c)] [])
theorem t29021_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,5,0,2,7] [] [] t29021 = true := by
  decide +kernel
def t29020 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t29020_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,5,0,2,7] [] [] t29020 = true := by
  decide +kernel
def t29019 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t29019_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,5,0,2,7] [8] [] t29019 = true := by
  decide +kernel
def t29014 : CertTree := (.dual 4 [(1,p 0x4a102c91c318818c2),(1,p 0x842059218c6),(1,p 0x2108162108),(1,p 0x162108)] [])
theorem t29014_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,0,8,2,7] [] [] t29014 = true := by
  decide +kernel
def t29013 : CertTree := (.advance 9 11 t54371)
theorem t29013_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,8,0,2,7] [] [] t29013 = true := by
  dsimp only [t29013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54371_ok]
  decide +kernel
def t29012 : CertTree := (.advance 9 11 t54370)
theorem t29012_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,5,0,0,2,7] [] [] t29012 = true := by
  dsimp only [t29012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54370_ok]
  decide +kernel
def t29011 : CertTree := (.advance 9 11 t54369)
theorem t29011_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,5,0,0,2,7] [] [] t29011 = true := by
  dsimp only [t29011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54369_ok]
  decide +kernel
def t29010 : CertTree := (.conflictDup 1 3 5 7)
theorem t29010_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,5,0,0,2,7] [] [] t29010 = true := by
  decide +kernel
def t29009 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t29009_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,0,0,2,7] [8] [] t29009 = true := by
  decide +kernel
def t14779 : CertTree := (.branch false t29025 [(2,t29026),(3,t29027),(5,t29028),(6,t29029),(8,t29030)])
theorem t14779_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,5,0,2,7] [] [] t14779 = true := by
  dsimp only [t14779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29025_ok,t29026_ok,t29027_ok,t29028_ok,t29029_ok,t29030_ok]
  decide +kernel
def t14778 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t14778_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,5,7,2,0] [] [] t14778 = true := by
  decide +kernel
def t14777 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96940a49c890628d2c518820c2),(454,p 0x5cb5a8b96940949c890628d2c518820c2),(455,p 0x5cb5a8b96940949c890628d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t14777_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,7,5,0,2,0] [] [] t14777 = true := by
  decide +kernel
def t14776 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941520e610728d2c518828c2),(417,p 0x5cb5a8b96941520e610728d24418820c2),(5000,p 0x5ad6)] [])
theorem t14776_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,0,5,0,2,0] [] [] t14776 = true := by
  decide +kernel
def t14775 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831431882c518820c2),(454,p 0x5cb5a8b96941344831431882c518820c2),(455,p 0x5cb5a8b969413448314318824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t14775_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,0,5,0,2,0] [] [] t14775 = true := by
  decide +kernel
def t14774 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831468a41852082102),(454,p 0x5cb5a8b96941344831468a41852082102),(455,p 0x5cb5a8b96941344831468841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t14774_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,0,5,0,2,0] [] [] t14774 = true := by
  decide +kernel
def t14773 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e990628f34518828c2),(1,p 0xb96b5172d282688e628d2c418820c2),(2,p 0xb96b5172d282288e628d24418820c2),(3,p 0x2e5ad42d292278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t14773_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,5,0,2,0] [7] [] t14773 = true := by
  decide +kernel
def t14772 : CertTree := (.branch false t29019 [(2,t29020),(4,t29021),(5,t29022),(6,t29023),(8,t29024)])
theorem t14772_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,5,0,2,7] [] [] t14772 = true := by
  dsimp only [t14772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29019_ok,t29020_ok,t29021_ok,t29022_ok,t29023_ok,t29024_ok]
  decide +kernel
def t14771 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e9a2394834518828c2),(1,p 0x5cb5a85ad22d682689e31482c418820c2),(2,p 0x5cb5a85ad22d682289e314824418820c2),(3,p 0x2e5ad42d692279a29481c318818c2),(1,p 0x5cb5a879a294a),(15,p 0x5ad6)] [])
theorem t14771_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,5,7,2,0] [] [] t14771 = true := by
  decide +kernel
def t14770 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96940a49c8a231482c518820c2),(454,p 0x5cb5a8b96940949c8a231482c518820c2),(455,p 0x5cb5a8b96940949c8a2314824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t14770_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,7,5,0,2,0] [] [] t14770 = true := by
  decide +kernel
def t14769 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941520e62231482c518828c2),(417,p 0x5cb5a8b96941520e622314824418820c2),(5000,p 0x5ad6)] [])
theorem t14769_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,0,5,0,2,0] [] [] t14769 = true := by
  decide +kernel
def t14768 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831431882c518820c2),(454,p 0x5cb5a8b96941344831431882c518820c2),(455,p 0x5cb5a8b969413448314318824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t14768_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,0,5,0,2,0] [] [] t14768 = true := by
  decide +kernel
def t14767 : CertTree := (.dual 48 [(2,p 0x5cb5a8b9694174d11ca40c51852882942),(1,p 0x172d6a2e5a504d13c62902946),(2,p 0xb96b5172d282289e3148),(3,p 0x2e5ad42d292279a2948),(1,p 0x5cb5a879a294a),(15,p 0x5ad6)] [])
theorem t14767_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,0,5,0,2,0] [] [] t14767 = true := by
  decide +kernel
def t14766 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e9a2394834518828c2),(1,p 0xb96b5172d282689e31482c418820c2),(2,p 0xb96b5172d282289e314824418820c2),(3,p 0x2e5ad42d292279a29481c318818c2),(1,p 0x5cb5a879a294a),(15,p 0x5ad6)] [])
theorem t14766_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,5,0,2,0] [7] [] t14766 = true := by
  decide +kernel
def t14758 : CertTree := (.branch false t29009 [(2,t29010),(3,t29011),(4,t29012),(7,t29013),(8,t29014)])
theorem t14758_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,0,0,2,7] [] [] t14758 = true := by
  dsimp only [t14758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29009_ok,t29010_ok,t29011_ok,t29012_ok,t29013_ok,t29014_ok]
  decide +kernel
def t14757 : CertTree := (.dual 10003 [(97,p 0x5cb5a85ad25cb41c5a0c54f34518828c2),(486,p 0x5cb5a85ad25cb41c520c44f24418820c2),(485,p 0x5cb5a85ad254841c420c3cd24418820c2),(291,p 0xb96b50b5a442103491c318818c2),(2330,p 0x5cb5a859218c6)] [])
theorem t14757_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,0,7,2,0] [] [] t14757 = true := by
  decide +kernel
def t14756 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t14756_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,7,0,2,0] [] [] t14756 = true := by
  decide +kernel
def t14755 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14755_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,5,0,0,2,0] [] [] t14755 = true := by
  decide +kernel
def t14754 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14754_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,5,0,0,2,0] [] [] t14754 = true := by
  decide +kernel
def t14753 : CertTree := (.conflictDup 0 3 5 7)
theorem t14753_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,5,0,0,2,0] [] [] t14753 = true := by
  decide +kernel
def t14752 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t14752_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,0,0,2,0] [7] [] t14752 = true := by
  decide +kernel
def t6872 : CertTree := (.branch false t14773 [(2,t14774),(3,t14775),(5,t14776),(6,t14777),(8,t14778),(10,t14779)])
theorem t6872_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,0,5,0,2,0] [] [] t6872 = true := by
  dsimp only [t6872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14773_ok,t14774_ok,t14775_ok,t14776_ok,t14777_ok,t14778_ok,t14779_ok]
  decide +kernel
def t6871 : CertTree := (.branch false t14766 [(2,t14767),(4,t14768),(5,t14769),(6,t14770),(8,t14771),(10,t14772)])
theorem t6871_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,0,5,0,2,0] [] [] t6871 = true := by
  dsimp only [t6871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14766_ok,t14767_ok,t14768_ok,t14769_ok,t14770_ok,t14771_ok,t14772_ok]
  decide +kernel
def t6870 : CertTree := (.dual 9999 [(263,p 0xb96b5172d282e9a278c41852082902),(614,p 0xb96b5172d282689e68a41842082102),(614,p 0xb96b51729282269a2108),(2193,p 0x172d6a1e6962108)] [])
theorem t6870_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,5,0,2,0] [] [] t6870 = true := by
  decide +kernel
def t6869 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t6869_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,5,0,2,0] [6] [] t6869 = true := by
  decide +kernel
def t6867 : CertTree := (.dual 10 [(1,p 0xb96b50b5a4a94838f3cb24418820c2),(1,p 0xb96b50b5a4a90838f3cb24318818c2),(2,p 0x5cb5a86962108)] [])
theorem t6867_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,0,6,2,0] [] [] t6867 = true := by
  decide +kernel
def t6866 : CertTree := (.dual 9999 [(476,p 0xb96b5172d2816939544f2c518828c2),(476,p 0xb96b5172d2816939344f2c518828c2),(477,p 0xb96b50f2c91c318818c2)] [])
theorem t6866_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,6,0,2,0] [] [] t6866 = true := by
  decide +kernel
def t6865 : CertTree := (.branch false t14752 [(2,t14753),(3,t14754),(4,t14755),(7,t14756),(8,t14757),(10,t14758)])
theorem t6865_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,5,0,0,2,0] [] [] t6865 = true := by
  dsimp only [t6865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14752_ok,t14753_ok,t14754_ok,t14755_ok,t14756_ok,t14757_ok,t14758_ok]
  decide +kernel
end Pure12L85
