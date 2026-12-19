import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189572 : CertTree := (.conflictDup 4 6 6 8)
theorem t189572_ok : checkTreeNode 12 85 14 [1,3,0,9,8,7,13,2,10,6,5] [] [] t189572 = true := by
  decide +kernel
def t189571 : CertTree := (.conflictDup 1 3 8 10)
theorem t189571_ok : checkTreeNode 12 85 14 [1,3,13,9,8,7,0,2,10,6,5] [] [] t189571 = true := by
  decide +kernel
def t189570 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t189570_ok : checkTreeNode 12 85 14 [1,3,0,9,8,7,0,2,10,6,5] [13] [] t189570 = true := by
  decide +kernel
def t189569 : CertTree := (.conflictDup 3 5 6 8)
theorem t189569_ok : checkTreeNode 12 85 14 [1,3,0,7,8,9,13,2,10,6,5] [] [] t189569 = true := by
  decide +kernel
def t189568 : CertTree := (.conflictDup 1 3 8 10)
theorem t189568_ok : checkTreeNode 12 85 14 [1,3,13,7,8,9,0,2,10,6,5] [] [] t189568 = true := by
  decide +kernel
def t189567 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t189567_ok : checkTreeNode 12 85 14 [1,3,0,7,8,9,0,2,10,6,5] [13] [] t189567 = true := by
  decide +kernel
def t163190 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163190_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,8,2,12,6,5] [] [] t163190 = true := by
  decide +kernel
def t163189 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163189_ok : checkTreeNode 12 85 13 [1,3,0,9,12,7,8,2,0,6,5] [] [] t163189 = true := by
  decide +kernel
def t163188 : CertTree := (.conflictDup 1 3 5 7)
theorem t163188_ok : checkTreeNode 12 85 13 [1,3,12,9,0,7,8,2,0,6,5] [] [] t163188 = true := by
  decide +kernel
def t163187 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163187_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,8,2,0,6,5] [12] [] t163187 = true := by
  decide +kernel
def t163186 : CertTree := (.branch false t189570 [(2,t189571),(6,t189572)])
theorem t163186_ok : checkTreeNode 12 85 13 [1,3,0,9,8,7,0,2,10,6,5] [] [] t163186 = true := by
  dsimp only [t163186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189570_ok,t189571_ok,t189572_ok]
  decide +kernel
def t163185 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t163185_ok : checkTreeNode 12 85 13 [1,3,0,0,7,9,8,2,12,6,5] [] [] t163185 = true := by
  decide +kernel
def t163184 : CertTree := (.conflictDup 3 5 5 8)
theorem t163184_ok : checkTreeNode 12 85 13 [1,3,0,12,7,9,8,2,0,6,5] [] [] t163184 = true := by
  decide +kernel
def t163183 : CertTree := (.conflictDup 0 3 4 6)
theorem t163183_ok : checkTreeNode 12 85 13 [1,3,12,0,7,9,8,2,0,6,5] [] [] t163183 = true := by
  decide +kernel
def t163182 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163182_ok : checkTreeNode 12 85 13 [1,3,0,0,7,9,8,2,0,6,5] [12] [] t163182 = true := by
  decide +kernel
def t163181 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163181_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,8,2,12,6,5] [] [] t163181 = true := by
  decide +kernel
def t163180 : CertTree := (.conflictDup 3 5 5 8)
theorem t163180_ok : checkTreeNode 12 85 13 [1,3,0,7,12,9,8,2,0,6,5] [] [] t163180 = true := by
  decide +kernel
def t163179 : CertTree := (.conflictDup 2 4 5 8)
theorem t163179_ok : checkTreeNode 12 85 13 [1,3,12,7,0,9,8,2,0,6,5] [] [] t163179 = true := by
  decide +kernel
def t163178 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163178_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,8,2,0,6,5] [12] [] t163178 = true := by
  decide +kernel
def t163177 : CertTree := (.branch false t189567 [(2,t189568),(6,t189569)])
theorem t163177_ok : checkTreeNode 12 85 13 [1,3,0,7,8,9,0,2,10,6,5] [] [] t163177 = true := by
  dsimp only [t163177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189567_ok,t189568_ok,t189569_ok]
  decide +kernel
def t125260 : CertTree := (.branch false t163187 [(2,t163188),(4,t163189),(8,t163190)])
theorem t125260_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,8,2,0,6,5] [] [] t125260 = true := by
  dsimp only [t125260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163187_ok,t163188_ok,t163189_ok,t163190_ok]
  decide +kernel
def t125259 : CertTree := (.advance 7 9 t163186)
theorem t125259_ok : checkTreeNode 12 85 12 [1,3,0,9,8,7,0,2,10,6,5] [] [] t125259 = true := by
  dsimp only [t125259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163186_ok]
  decide +kernel
def t125258 : CertTree := (.branch false t163182 [(2,t163183),(3,t163184),(8,t163185)])
theorem t125258_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,8,2,0,6,5] [] [] t125258 = true := by
  dsimp only [t125258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163182_ok,t163183_ok,t163184_ok,t163185_ok]
  decide +kernel
def t125257 : CertTree := (.branch false t163178 [(2,t163179),(4,t163180),(8,t163181)])
theorem t125257_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,8,2,0,6,5] [] [] t125257 = true := by
  dsimp only [t125257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163178_ok,t163179_ok,t163180_ok,t163181_ok]
  decide +kernel
def t125256 : CertTree := (.advance 7 9 t163177)
theorem t125256_ok : checkTreeNode 12 85 12 [1,3,0,7,8,9,0,2,10,6,5] [] [] t125256 = true := by
  dsimp only [t125256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163177_ok]
  decide +kernel
def t88428 : CertTree := (.advance 9 11 t125260)
theorem t88428_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,8,2,0,6,5] [] [] t88428 = true := by
  dsimp only [t88428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125260_ok]
  decide +kernel
def t88427 : CertTree := (.advance 9 11 t125259)
theorem t88427_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,2,10,6,5] [] [] t88427 = true := by
  dsimp only [t88427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125259_ok]
  decide +kernel
def t88426 : CertTree := (.conflictDup 3 5 5 7)
theorem t88426_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,10,2,0,6,5] [] [] t88426 = true := by
  decide +kernel
def t88425 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t88425_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,0,2,0,6,5] [] [] t88425 = true := by
  decide +kernel
def t88424 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88424_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,2,0,6,5] [10] [] t88424 = true := by
  decide +kernel
def t88423 : CertTree := (.conflictDup 1 3 7 9)
theorem t88423_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,2,10,6,5] [] [] t88423 = true := by
  decide +kernel
def t88422 : CertTree := (.conflictDup 1 3 6 8)
theorem t88422_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,10,2,0,6,5] [] [] t88422 = true := by
  decide +kernel
def t88421 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t88421_ok : checkTreeNode 12 85 11 [1,3,9,10,8,7,0,2,0,6,5] [] [] t88421 = true := by
  decide +kernel
def t88420 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t88420_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,2,0,6,5] [10] [] t88420 = true := by
  decide +kernel
def t88419 : CertTree := (.conflictDup 4 6 8 10)
theorem t88419_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,2,10,6,5] [] [] t88419 = true := by
  decide +kernel
def t88418 : CertTree := (.conflictDup 3 5 5 7)
theorem t88418_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,10,2,0,6,5] [] [] t88418 = true := by
  decide +kernel
def t88417 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88417_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,0,2,0,6,5] [] [] t88417 = true := by
  decide +kernel
def t88416 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88416_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,2,0,6,5] [10] [] t88416 = true := by
  decide +kernel
def t88415 : CertTree := (.advance 9 11 t125258)
theorem t88415_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,8,2,0,6,5] [] [] t88415 = true := by
  dsimp only [t88415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125258_ok]
  decide +kernel
def t88414 : CertTree := (.conflictDup 3 5 8 10)
theorem t88414_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,2,10,6,5] [] [] t88414 = true := by
  decide +kernel
def t88413 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88413_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,10,2,0,6,5] [] [] t88413 = true := by
  decide +kernel
def t88412 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88412_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,0,2,0,6,5] [] [] t88412 = true := by
  decide +kernel
def t88411 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88411_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,2,0,6,5] [10] [] t88411 = true := by
  decide +kernel
def t88410 : CertTree := (.conflictDup 1 3 7 9)
theorem t88410_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,0,2,10,6,5] [] [] t88410 = true := by
  decide +kernel
def t88409 : CertTree := (.conflictDup 1 3 6 8)
theorem t88409_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,10,2,0,6,5] [] [] t88409 = true := by
  decide +kernel
def t88408 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88408_ok : checkTreeNode 12 85 11 [1,3,9,10,7,8,0,2,0,6,5] [] [] t88408 = true := by
  decide +kernel
def t88407 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t88407_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,0,2,0,6,5] [10] [] t88407 = true := by
  decide +kernel
def t88406 : CertTree := (.conflictDup 4 6 8 10)
theorem t88406_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,0,2,10,6,5] [] [] t88406 = true := by
  decide +kernel
def t88405 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88405_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,10,2,0,6,5] [] [] t88405 = true := by
  decide +kernel
def t88404 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t88404_ok : checkTreeNode 12 85 11 [1,3,10,8,7,9,0,2,0,6,5] [] [] t88404 = true := by
  decide +kernel
def t88403 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88403_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,0,2,0,6,5] [10] [] t88403 = true := by
  decide +kernel
def t88402 : CertTree := (.advance 9 11 t125257)
theorem t88402_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,8,2,0,6,5] [] [] t88402 = true := by
  dsimp only [t88402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125257_ok]
  decide +kernel
def t88401 : CertTree := (.conflictDup 3 5 8 10)
theorem t88401_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,2,10,6,5] [] [] t88401 = true := by
  decide +kernel
def t88400 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88400_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,10,2,0,6,5] [] [] t88400 = true := by
  decide +kernel
def t88399 : CertTree := (.conflictDup 2 4 4 6)
theorem t88399_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,0,2,0,6,5] [] [] t88399 = true := by
  decide +kernel
def t88398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88398_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,2,0,6,5] [10] [] t88398 = true := by
  decide +kernel
def t88397 : CertTree := (.advance 9 11 t125256)
theorem t88397_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,0,2,10,6,5] [] [] t88397 = true := by
  dsimp only [t88397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125256_ok]
  decide +kernel
def t88396 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88396_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,10,2,0,6,5] [] [] t88396 = true := by
  decide +kernel
def t88395 : CertTree := (.conflictDup 2 4 4 6)
theorem t88395_ok : checkTreeNode 12 85 11 [1,3,10,7,8,9,0,2,0,6,5] [] [] t88395 = true := by
  decide +kernel
def t88394 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88394_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,0,2,0,6,5] [10] [] t88394 = true := by
  decide +kernel
def t52522 : CertTree := (.conflictDup 7 9 9 11)
theorem t52522_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,8,2,9,6,5] [] [] t52522 = true := by
  decide +kernel
def t52521 : CertTree := (.dual 13 [(1,p 0x2e5a502d2714931134518828c2),(1,p 0x99294091c318818c2)] [])
theorem t52521_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,8,2,0,6,5] [] [] t52521 = true := by
  decide +kernel
def t52520 : CertTree := (.advance 6 8 t88428)
theorem t52520_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,8,2,0,6,5] [] [] t52520 = true := by
  dsimp only [t52520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88428_ok]
  decide +kernel
def t52519 : CertTree := (.dual 9996 [(128,p 0x5cb4a05a4e2d262288e41852082902),(769,p 0x5cb4a05a4e29262278a41842082102),(2180,p 0x162108)] [])
theorem t52519_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,8,2,0,6,5] [] [] t52519 = true := by
  decide +kernel
def t52518 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t52518_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,8,2,0,6,5] [9] [] t52518 = true := by
  decide +kernel
def t52517 : CertTree := (.conflictDup 7 9 9 11)
theorem t52517_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,2,9,6,5] [] [] t52517 = true := by
  decide +kernel
def t52516 : CertTree := (.conflictDup 6 8 9 11)
theorem t52516_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,9,2,0,6,5] [] [] t52516 = true := by
  decide +kernel
def t52515 : CertTree := (.branch false t88424 [(2,t88425),(6,t88426),(8,t88427)])
theorem t52515_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,0,2,0,6,5] [] [] t52515 = true := by
  dsimp only [t52515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88424_ok,t88425_ok,t88426_ok,t88427_ok]
  decide +kernel
def t52514 : CertTree := (.branch false t88420 [(3,t88421),(6,t88422),(8,t88423)])
theorem t52514_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,0,2,0,6,5] [] [] t52514 = true := by
  dsimp only [t52514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88420_ok,t88421_ok,t88422_ok,t88423_ok]
  decide +kernel
def t52513 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52513_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,2,0,6,5] [9] [] t52513 = true := by
  decide +kernel
def t52512 : CertTree := (.conflictDup 7 9 9 11)
theorem t52512_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,2,9,6,5] [] [] t52512 = true := by
  decide +kernel
def t52511 : CertTree := (.conflictDup 6 8 9 11)
theorem t52511_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,9,2,0,6,5] [] [] t52511 = true := by
  decide +kernel
def t52510 : CertTree := (.branch false t88416 [(2,t88417),(6,t88418),(8,t88419)])
theorem t52510_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,0,2,0,6,5] [] [] t52510 = true := by
  dsimp only [t52510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88416_ok,t88417_ok,t88418_ok,t88419_ok]
  decide +kernel
def t52509 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t52509_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,0,2,0,6,5] [] [] t52509 = true := by
  decide +kernel
def t52508 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52508_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,2,0,6,5] [9] [] t52508 = true := by
  decide +kernel
def t52507 : CertTree := (.conflictDup 7 9 9 11)
theorem t52507_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,8,2,9,6,5] [] [] t52507 = true := by
  decide +kernel
def t52506 : CertTree := (.advance 6 8 t88415)
theorem t52506_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,8,2,0,6,5] [] [] t52506 = true := by
  dsimp only [t52506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88415_ok]
  decide +kernel
def t52505 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t52505_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,8,2,0,6,5] [] [] t52505 = true := by
  decide +kernel
def t52504 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831468a41852082902),(417,p 0x5cb4a0524e44831468841842082102),(1250,p 0x318c)] [])
theorem t52504_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,8,2,0,6,5] [] [] t52504 = true := by
  decide +kernel
def t52503 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t52503_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,8,2,0,6,5] [9] [] t52503 = true := by
  decide +kernel
def t52502 : CertTree := (.conflictDup 7 9 9 11)
theorem t52502_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,2,9,6,5] [] [] t52502 = true := by
  decide +kernel
def t52501 : CertTree := (.conflictDup 6 8 9 11)
theorem t52501_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,9,2,0,6,5] [] [] t52501 = true := by
  decide +kernel
def t52500 : CertTree := (.branch false t88411 [(2,t88412),(6,t88413),(8,t88414)])
theorem t52500_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,0,2,0,6,5] [] [] t52500 = true := by
  dsimp only [t52500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88411_ok,t88412_ok,t88413_ok,t88414_ok]
  decide +kernel
def t52499 : CertTree := (.branch false t88407 [(3,t88408),(6,t88409),(8,t88410)])
theorem t52499_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,0,2,0,6,5] [] [] t52499 = true := by
  dsimp only [t52499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88407_ok,t88408_ok,t88409_ok,t88410_ok]
  decide +kernel
def t52498 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52498_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,2,0,6,5] [9] [] t52498 = true := by
  decide +kernel
def t52497 : CertTree := (.conflictDup 7 9 9 11)
theorem t52497_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,0,2,9,6,5] [] [] t52497 = true := by
  decide +kernel
def t52496 : CertTree := (.conflictDup 6 8 9 11)
theorem t52496_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,9,2,0,6,5] [] [] t52496 = true := by
  decide +kernel
def t52495 : CertTree := (.branch false t88403 [(2,t88404),(6,t88405),(8,t88406)])
theorem t52495_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,0,2,0,6,5] [] [] t52495 = true := by
  dsimp only [t52495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88403_ok,t88404_ok,t88405_ok,t88406_ok]
  decide +kernel
def t52494 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t52494_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,0,2,0,6,5] [] [] t52494 = true := by
  decide +kernel
def t52493 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52493_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,0,2,0,6,5] [9] [] t52493 = true := by
  decide +kernel
def t52492 : CertTree := (.conflictDup 7 9 9 11)
theorem t52492_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,8,2,9,6,5] [] [] t52492 = true := by
  decide +kernel
def t52491 : CertTree := (.advance 6 8 t88402)
theorem t52491_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,8,2,0,6,5] [] [] t52491 = true := by
  dsimp only [t52491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88402_ok]
  decide +kernel
def t52490 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831431882c518828c2),(417,p 0x5cb4a0524e448314318824418820c2),(1250,p 0x318c)] [])
theorem t52490_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,8,2,0,6,5] [] [] t52490 = true := by
  decide +kernel
def t52489 : CertTree := (.dual 9999 [(833,p 0x5cb4a05a4e4d11ca40a51852882942),(834,p 0x4c94a08962948)] [])
theorem t52489_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,8,2,0,6,5] [] [] t52489 = true := by
  decide +kernel
def t52488 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t52488_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,8,2,0,6,5] [9] [] t52488 = true := by
  decide +kernel
def t52487 : CertTree := (.conflictDup 7 9 9 11)
theorem t52487_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,2,9,6,5] [] [] t52487 = true := by
  decide +kernel
def t52486 : CertTree := (.conflictDup 6 8 9 11)
theorem t52486_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,9,2,0,6,5] [] [] t52486 = true := by
  decide +kernel
def t52485 : CertTree := (.branch false t88398 [(2,t88399),(6,t88400),(8,t88401)])
theorem t52485_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,0,2,0,6,5] [] [] t52485 = true := by
  dsimp only [t52485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88398_ok,t88399_ok,t88400_ok,t88401_ok]
  decide +kernel
def t52484 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t52484_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,0,2,0,6,5] [] [] t52484 = true := by
  decide +kernel
def t52483 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52483_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,2,0,6,5] [9] [] t52483 = true := by
  decide +kernel
def t52482 : CertTree := (.conflictDup 7 9 9 11)
theorem t52482_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,0,2,9,6,5] [] [] t52482 = true := by
  decide +kernel
def t52481 : CertTree := (.conflictDup 6 8 9 11)
theorem t52481_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,9,2,0,6,5] [] [] t52481 = true := by
  decide +kernel
def t52480 : CertTree := (.branch false t88394 [(2,t88395),(6,t88396),(8,t88397)])
theorem t52480_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,0,2,0,6,5] [] [] t52480 = true := by
  dsimp only [t52480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88394_ok,t88395_ok,t88396_ok,t88397_ok]
  decide +kernel
def t52479 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t52479_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,0,2,0,6,5] [] [] t52479 = true := by
  decide +kernel
def t52478 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52478_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,0,2,0,6,5] [9] [] t52478 = true := by
  decide +kernel
def t27858 : CertTree := (.conflictDup 0 3 9 11)
theorem t27858_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,2,0,8,3] [] [] t27858 = true := by
  decide +kernel
def t27857 : CertTree := (.conflictDup 1 3 7 9)
theorem t27857_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,2,8,0,3] [] [] t27857 = true := by
  decide +kernel
def t27856 : CertTree := (.conflictDup 1 3 6 8)
theorem t27856_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,8,2,0,0,3] [] [] t27856 = true := by
  decide +kernel
def t27855 : CertTree := (.dual 9999 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108)] [])
theorem t27855_ok : checkTreeNode 12 85 9 [1,4,6,0,8,7,0,2,0,0,3] [] [] t27855 = true := by
  decide +kernel
def t27854 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t27854_ok : checkTreeNode 12 85 9 [1,4,6,8,0,7,0,2,0,0,3] [] [] t27854 = true := by
  decide +kernel
def t27853 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t27853_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,2,0,0,3] [8] [] t27853 = true := by
  decide +kernel
def t27683 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t27683_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,7,2,8,6,5] [] [] t27683 = true := by
  decide +kernel
def t27682 : CertTree := (.dual 9 [(1,p 0xb96940a49c4a4c44d2c418820c2),(2,p 0x59218c6)] [])
theorem t27682_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,7,2,0,6,5] [] [] t27682 = true := by
  decide +kernel
def t27681 : CertTree := (.dual 20 [(1,p 0xb96940b49c99062912c518828c2),(1,p 0xb96940b49c990628d2c518828c2),(2,p 0x631818c6)] [])
theorem t27681_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,7,2,0,6,5] [] [] t27681 = true := by
  decide +kernel
def t27680 : CertTree := (.dual 5001 [(470,p 0xb96940b49c9a239482c518828c2),(43,p 0xb96940949c89a294824418820c2),(171,p 0x1a294a1c318818c2),(427,p 0x318c)] [])
theorem t27680_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,7,2,0,6,5] [] [] t27680 = true := by
  decide +kernel
def t27679 : CertTree := (.conflictDup 1 3 9 11)
theorem t27679_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,7,2,0,6,5] [] [] t27679 = true := by
  decide +kernel
def t27678 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t27678_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,7,2,0,6,5] [8] [] t27678 = true := by
  decide +kernel
def t27677 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t27677_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,2,8,6,5] [] [] t27677 = true := by
  decide +kernel
def t27676 : CertTree := (.branch false t52518 [(2,t52519),(3,t52520),(4,t52521),(8,t52522)])
theorem t27676_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,8,2,0,6,5] [] [] t27676 = true := by
  dsimp only [t27676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52518_ok,t52519_ok,t52520_ok,t52521_ok,t52522_ok]
  decide +kernel
def t27675 : CertTree := (.branch false t52513 [(2,t52514),(3,t52515),(6,t52516),(8,t52517)])
theorem t27675_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,0,2,0,6,5] [] [] t27675 = true := by
  dsimp only [t27675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52513_ok,t52514_ok,t52515_ok,t52516_ok,t52517_ok]
  decide +kernel
def t27674 : CertTree := (.branch false t52508 [(2,t52509),(4,t52510),(6,t52511),(8,t52512)])
theorem t27674_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,0,2,0,6,5] [] [] t27674 = true := by
  dsimp only [t27674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52508_ok,t52509_ok,t52510_ok,t52511_ok,t52512_ok]
  decide +kernel
def t27673 : CertTree := (.conflictDup 1 3 9 11)
theorem t27673_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,0,2,0,6,5] [] [] t27673 = true := by
  decide +kernel
def t27672 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27672_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,2,0,6,5] [8] [] t27672 = true := by
  decide +kernel
def t27671 : CertTree := (.dual 11 [(1,p 0x2688e628d2c418820c2),(1,p 0x2688c628d24318818c2)] [])
theorem t27671_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,2,8,6,5] [] [] t27671 = true := by
  decide +kernel
def t27670 : CertTree := (.branch false t52503 [(2,t52504),(3,t52505),(5,t52506),(8,t52507)])
theorem t27670_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,8,2,0,6,5] [] [] t27670 = true := by
  dsimp only [t27670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52503_ok,t52504_ok,t52505_ok,t52506_ok,t52507_ok]
  decide +kernel
def t27669 : CertTree := (.branch false t52498 [(2,t52499),(3,t52500),(6,t52501),(8,t52502)])
theorem t27669_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,0,2,0,6,5] [] [] t27669 = true := by
  dsimp only [t27669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52498_ok,t52499_ok,t52500_ok,t52501_ok,t52502_ok]
  decide +kernel
def t27668 : CertTree := (.branch false t52493 [(2,t52494),(5,t52495),(6,t52496),(8,t52497)])
theorem t27668_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,0,2,0,6,5] [] [] t27668 = true := by
  dsimp only [t27668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52493_ok,t52494_ok,t52495_ok,t52496_ok,t52497_ok]
  decide +kernel
def t27667 : CertTree := (.conflictDup 1 3 9 11)
theorem t27667_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,0,2,0,6,5] [] [] t27667 = true := by
  decide +kernel
def t27666 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27666_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,2,0,6,5] [8] [] t27666 = true := by
  decide +kernel
def t27665 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t27665_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,2,8,6,5] [] [] t27665 = true := by
  decide +kernel
def t27664 : CertTree := (.branch false t52488 [(2,t52489),(4,t52490),(5,t52491),(8,t52492)])
theorem t27664_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,8,2,0,6,5] [] [] t27664 = true := by
  dsimp only [t27664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52488_ok,t52489_ok,t52490_ok,t52491_ok,t52492_ok]
  decide +kernel
def t27663 : CertTree := (.branch false t52483 [(2,t52484),(4,t52485),(6,t52486),(8,t52487)])
theorem t27663_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,0,2,0,6,5] [] [] t27663 = true := by
  dsimp only [t27663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52483_ok,t52484_ok,t52485_ok,t52486_ok,t52487_ok]
  decide +kernel
def t27662 : CertTree := (.branch false t52478 [(2,t52479),(5,t52480),(6,t52481),(8,t52482)])
theorem t27662_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,0,2,0,6,5] [] [] t27662 = true := by
  dsimp only [t27662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52478_ok,t52479_ok,t52480_ok,t52481_ok,t52482_ok]
  decide +kernel
def t27661 : CertTree := (.conflictDup 1 3 9 11)
theorem t27661_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,0,2,0,6,5] [] [] t27661 = true := by
  decide +kernel
def t27660 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27660_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,2,0,6,5] [8] [] t27660 = true := by
  decide +kernel
def t14043 : CertTree := (.conflictDup 1 3 9 11)
theorem t14043_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,2,0,7,3] [] [] t14043 = true := by
  decide +kernel
def t14042 : CertTree := (.dual 9999 [(1333,p 0x2e5a922d482689e68a41842082102),(667,p 0x2d4a226962108),(667,p 0xa52879a294a)] [])
theorem t14042_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,2,7,0,3] [] [] t14042 = true := by
  decide +kernel
def t14041 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c9a278c41852082902),(1429,p 0x174c94a06962108),(714,p 0xb5286962108)] [])
theorem t14041_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,7,2,0,0,3] [] [] t14041 = true := by
  decide +kernel
def t14040 : CertTree := (.branch false t27853 [(3,t27854),(4,t27855),(6,t27856),(8,t27857),(9,t27858)])
theorem t14040_ok : checkTreeNode 12 85 8 [1,4,6,0,0,7,0,2,0,0,3] [] [] t14040 = true := by
  dsimp only [t14040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27853_ok,t27854_ok,t27855_ok,t27856_ok,t27857_ok,t27858_ok]
  decide +kernel
def t14039 : CertTree := (.dual 11 [(1,p 0x2eb96941344831468a41852082902),(2,p 0x2e99294113463142108)] [])
theorem t14039_ok : checkTreeNode 12 85 8 [1,4,6,0,7,0,0,2,0,0,3] [] [] t14039 = true := by
  decide +kernel
def t14038 : CertTree := (.dual 10000 [(135,p 0x2eb96941345118a40a51852882942),(1216,p 0xbae5a504d13c62902946),(271,p 0x5d325282289a2948),(675,p 0xb52879a294a)] [])
theorem t14038_ok : checkTreeNode 12 85 8 [1,4,6,7,0,0,0,2,0,0,3] [] [] t14038 = true := by
  decide +kernel
def t14037 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a278c41852082902),(1,p 0x5d72d282689e68a41842082102),(2,p 0x5d72d282289e68841842082102),(3,p 0x172d292279a2908),(1,p 0x2d4a1e6962108)] [])
theorem t14037_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,2,0,0,3] [7] [] t14037 = true := by
  decide +kernel
def t13931 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t13931_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,2,7,6,5] [] [] t13931 = true := by
  decide +kernel
def t13930 : CertTree := (.branch false t27678 [(2,t27679),(3,t27680),(4,t27681),(5,t27682),(8,t27683)])
theorem t13930_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,2,0,6,5] [] [] t13930 = true := by
  dsimp only [t13930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27678_ok,t27679_ok,t27680_ok,t27681_ok,t27682_ok,t27683_ok]
  decide +kernel
def t13929 : CertTree := (.branch false t27672 [(2,t27673),(3,t27674),(4,t27675),(6,t27676),(8,t27677)])
theorem t13929_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,2,0,6,5] [] [] t13929 = true := by
  dsimp only [t13929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27672_ok,t27673_ok,t27674_ok,t27675_ok,t27676_ok,t27677_ok]
  decide +kernel
def t13928 : CertTree := (.branch false t27666 [(2,t27667),(3,t27668),(5,t27669),(6,t27670),(8,t27671)])
theorem t13928_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,2,0,6,5] [] [] t13928 = true := by
  dsimp only [t13928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27666_ok,t27667_ok,t27668_ok,t27669_ok,t27670_ok,t27671_ok]
  decide +kernel
def t13927 : CertTree := (.branch false t27660 [(2,t27661),(4,t27662),(5,t27663),(6,t27664),(8,t27665)])
theorem t13927_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,2,0,6,5] [] [] t13927 = true := by
  dsimp only [t13927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27660_ok,t27661_ok,t27662_ok,t27663_ok,t27664_ok,t27665_ok]
  decide +kernel
def t13926 : CertTree := (.conflictDup 0 3 9 11)
theorem t13926_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,2,0,6,5] [] [] t13926 = true := by
  decide +kernel
def t13925 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t13925_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,2,0,6,5] [7] [] t13925 = true := by
  decide +kernel
def t6440 : CertTree := (.branch false t14037 [(3,t14038),(4,t14039),(5,t14040),(6,t14041),(8,t14042),(9,t14043)])
theorem t6440_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,0,2,0,0,3] [] [] t6440 = true := by
  dsimp only [t6440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14037_ok,t14038_ok,t14039_ok,t14040_ok,t14041_ok,t14042_ok,t14043_ok]
  decide +kernel
def t6439 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t6439_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,2,0,0,3] [6] [] t6439 = true := by
  decide +kernel
def t6315 : CertTree := (.branch false t13925 [(2,t13926),(3,t13927),(4,t13928),(5,t13929),(6,t13930),(8,t13931)])
theorem t6315_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,2,0,6,5] [] [] t6315 = true := by
  dsimp only [t6315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13925_ok,t13926_ok,t13927_ok,t13928_ok,t13929_ok,t13930_ok,t13931_ok]
  decide +kernel
end Pure12L85
