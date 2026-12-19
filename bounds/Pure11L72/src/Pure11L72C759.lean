import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230069 : CertTree := (.conflictDup 2 6 6 10)
theorem t230069_ok : checkTreeNode 11 72 18 [1,4,7,17,3,6,10,8,13,2] [14] [] t230069 = true := by
  decide +kernel
def t230068 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230068_ok : checkTreeNode 11 72 18 [1,4,7,0,3,6,10,8,13,2] [17,14] [] t230068 = true := by
  decide +kernel
def t229153 : CertTree := (.branch false t230068 [(3,t230069)])
theorem t229153_ok : checkTreeNode 11 72 17 [1,4,7,0,3,6,10,8,13,2] [14] [] t229153 = true := by
  dsimp only [t229153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230068_ok,t230069_ok]
  decide +kernel
def t229152 : CertTree := (.conflictDup 3 6 7 10)
theorem t229152_ok : checkTreeNode 11 72 17 [1,4,7,16,3,6,8,10,13,2] [] [] t229152 = true := by
  decide +kernel
def t229151 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t229151_ok : checkTreeNode 11 72 17 [1,4,7,0,3,6,8,10,13,2] [16] [] t229151 = true := by
  decide +kernel
def t229150 : CertTree := (.conflictDup 1 5 6 10)
theorem t229150_ok : checkTreeNode 11 72 17 [1,4,16,6,3,11,12,7,8,2] [13] [] t229150 = true := by
  decide +kernel
def t229149 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229149_ok : checkTreeNode 11 72 17 [1,4,0,6,3,11,12,7,8,2] [16,13] [] t229149 = true := by
  decide +kernel
def t227021 : CertTree := (.conflictDup 0 4 7 10)
theorem t227021_ok : checkTreeNode 11 72 16 [1,4,14,8,3,6,7,15,10,2] [] [] t227021 = true := by
  decide +kernel
def t227020 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227020_ok : checkTreeNode 11 72 16 [1,4,14,8,3,6,7,0,10,2] [15] [] t227020 = true := by
  decide +kernel
def t227019 : CertTree := (.conflictDup 2 5 7 10)
theorem t227019_ok : checkTreeNode 11 72 16 [1,4,15,7,3,6,8,12,11,2] [] [] t227019 = true := by
  decide +kernel
def t227018 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t227018_ok : checkTreeNode 11 72 16 [1,4,0,7,3,6,8,12,11,2] [15] [] t227018 = true := by
  decide +kernel
def t227017 : CertTree := (.advance 5 7 t229153)
theorem t227017_ok : checkTreeNode 11 72 16 [1,4,7,0,3,6,10,8,13,2] [14] [] t227017 = true := by
  dsimp only [t227017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229153_ok]
  decide +kernel
def t227016 : CertTree := (.branch false t229151 [(3,t229152)])
theorem t227016_ok : checkTreeNode 11 72 16 [1,4,7,0,3,6,8,10,13,2] [] [] t227016 = true := by
  dsimp only [t227016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229151_ok,t229152_ok]
  decide +kernel
def t227015 : CertTree := (.branch false t229149 [(2,t229150)])
theorem t227015_ok : checkTreeNode 11 72 16 [1,4,0,6,3,11,12,7,8,2] [13] [] t227015 = true := by
  dsimp only [t227015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229149_ok,t229150_ok]
  decide +kernel
def t222953 : CertTree := (.conflictDup 3 7 7 9)
theorem t222953_ok : checkTreeNode 11 72 15 [1,4,0,8,3,6,7,14,10,2] [] [] t222953 = true := by
  decide +kernel
def t222952 : CertTree := (.branch false t227020 [(7,t227021)])
theorem t222952_ok : checkTreeNode 11 72 15 [1,4,14,8,3,6,7,0,10,2] [] [] t222952 = true := by
  dsimp only [t222952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227020_ok,t227021_ok]
  decide +kernel
def t222951 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t222951_ok : checkTreeNode 11 72 15 [1,4,0,8,3,6,7,0,10,2] [14] [] t222951 = true := by
  decide +kernel
def t222950 : CertTree := (.branch false t227018 [(2,t227019)])
theorem t222950_ok : checkTreeNode 11 72 15 [1,4,0,7,3,6,8,12,11,2] [] [] t222950 = true := by
  dsimp only [t222950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227018_ok,t227019_ok]
  decide +kernel
def t222949 : CertTree := (.conflictDup 3 6 7 10)
theorem t222949_ok : checkTreeNode 11 72 15 [1,4,7,14,3,6,10,8,13,2] [] [] t222949 = true := by
  decide +kernel
def t222948 : CertTree := (.advance 8 10 t227017)
theorem t222948_ok : checkTreeNode 11 72 15 [1,4,7,0,3,6,10,8,13,2] [14] [] t222948 = true := by
  dsimp only [t222948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227017_ok]
  decide +kernel
def t222947 : CertTree := (.advance 8 10 t227016)
theorem t222947_ok : checkTreeNode 11 72 15 [1,4,7,0,3,6,8,10,13,2] [] [] t222947 = true := by
  dsimp only [t222947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227016_ok]
  decide +kernel
def t222946 : CertTree := (.conflictDup 0 5 6 10)
theorem t222946_ok : checkTreeNode 11 72 15 [1,4,14,6,3,13,11,7,8,2] [12] [] t222946 = true := by
  decide +kernel
def t222945 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222945_ok : checkTreeNode 11 72 15 [1,4,0,6,3,13,11,7,8,2] [14,12] [] t222945 = true := by
  decide +kernel
def t222944 : CertTree := (.advance 7 9 t227015)
theorem t222944_ok : checkTreeNode 11 72 15 [1,4,0,6,3,11,12,7,8,2] [13] [] t222944 = true := by
  dsimp only [t222944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227015_ok]
  decide +kernel
def t222943 : CertTree := (.conflictDup 1 5 6 9)
theorem t222943_ok : checkTreeNode 11 72 15 [1,4,14,6,3,13,12,7,8,2] [11] [] t222943 = true := by
  decide +kernel
def t222942 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222942_ok : checkTreeNode 11 72 15 [1,4,0,6,3,13,12,7,8,2] [14,11] [] t222942 = true := by
  decide +kernel
def t222941 : CertTree := (.conflictDup 0 4 7 10)
theorem t222941_ok : checkTreeNode 11 72 15 [1,4,14,6,3,8,7,13,10,2] [] [] t222941 = true := by
  decide +kernel
def t222940 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t222940_ok : checkTreeNode 11 72 15 [1,4,0,6,3,8,7,13,10,2] [14] [] t222940 = true := by
  decide +kernel
def t222939 : CertTree := (.conflictDup 0 4 7 10)
theorem t222939_ok : checkTreeNode 11 72 15 [1,4,14,6,3,7,8,12,11,2] [] [] t222939 = true := by
  decide +kernel
def t222938 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t222938_ok : checkTreeNode 11 72 15 [1,4,0,6,3,7,8,12,11,2] [14] [] t222938 = true := by
  decide +kernel
def t213465 : CertTree := (.conflictDup 1 3 7 10)
theorem t213465_ok : checkTreeNode 11 72 14 [1,4,13,11,3,6,12,7,8,2] [] [] t213465 = true := by
  decide +kernel
def t213464 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t213464_ok : checkTreeNode 11 72 14 [1,4,0,11,3,6,12,7,8,2] [13] [] t213464 = true := by
  decide +kernel
def t213463 : CertTree := (.conflictDup 3 6 6 8)
theorem t213463_ok : checkTreeNode 11 72 14 [1,4,0,11,3,6,13,7,8,2] [12] [] t213463 = true := by
  decide +kernel
def t213462 : CertTree := (.conflictDup 1 3 7 10)
theorem t213462_ok : checkTreeNode 11 72 14 [1,4,13,11,3,6,0,7,8,2] [12] [] t213462 = true := by
  decide +kernel
def t213461 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t213461_ok : checkTreeNode 11 72 14 [1,4,0,11,3,6,0,7,8,2] [13,12] [] t213461 = true := by
  decide +kernel
def t213460 : CertTree := (.branch false t222951 [(2,t222952),(7,t222953)])
theorem t213460_ok : checkTreeNode 11 72 14 [1,4,0,8,3,6,7,0,10,2] [] [] t213460 = true := by
  dsimp only [t213460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222951_ok,t222952_ok,t222953_ok]
  decide +kernel
def t213459 : CertTree := (.advance 5 7 t222950)
theorem t213459_ok : checkTreeNode 11 72 14 [1,4,0,7,3,6,8,12,11,2] [] [] t213459 = true := by
  dsimp only [t213459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222950_ok]
  decide +kernel
def t213458 : CertTree := (.branch false t222948 [(3,t222949)])
theorem t213458_ok : checkTreeNode 11 72 14 [1,4,7,0,3,6,10,8,13,2] [] [] t213458 = true := by
  dsimp only [t213458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222948_ok,t222949_ok]
  decide +kernel
def t213457 : CertTree := (.conflictDup 1 4 5 8)
theorem t213457_ok : checkTreeNode 11 72 14 [1,4,7,13,3,6,10,8,0,2] [] [] t213457 = true := by
  decide +kernel
def t213456 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t213456_ok : checkTreeNode 11 72 14 [1,4,7,0,3,6,10,8,0,2] [13] [] t213456 = true := by
  decide +kernel
def t213455 : CertTree := (.advance 5 7 t222947)
theorem t213455_ok : checkTreeNode 11 72 14 [1,4,7,0,3,6,8,10,13,2] [] [] t213455 = true := by
  dsimp only [t213455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222947_ok]
  decide +kernel
def t213454 : CertTree := (.conflictDup 1 4 5 8)
theorem t213454_ok : checkTreeNode 11 72 14 [1,4,7,13,3,6,8,10,0,2] [] [] t213454 = true := by
  decide +kernel
def t213453 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t213453_ok : checkTreeNode 11 72 14 [1,4,7,0,3,6,8,10,0,2] [13] [] t213453 = true := by
  decide +kernel
def t213452 : CertTree := (.branch false t222945 [(2,t222946)])
theorem t213452_ok : checkTreeNode 11 72 14 [1,4,0,6,3,13,11,7,8,2] [12] [] t213452 = true := by
  dsimp only [t213452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222945_ok,t222946_ok]
  decide +kernel
def t213451 : CertTree := (.conflictDup 1 3 7 10)
theorem t213451_ok : checkTreeNode 11 72 14 [1,4,13,6,3,0,11,7,8,2] [12] [] t213451 = true := by
  decide +kernel
def t213450 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213450_ok : checkTreeNode 11 72 14 [1,4,0,6,3,0,11,7,8,2] [13,12] [] t213450 = true := by
  decide +kernel
def t213449 : CertTree := (.conflictDup 1 3 7 10)
theorem t213449_ok : checkTreeNode 11 72 14 [1,4,13,6,3,11,12,7,8,2] [] [] t213449 = true := by
  decide +kernel
def t213448 : CertTree := (.advance 4 6 t222944)
theorem t213448_ok : checkTreeNode 11 72 14 [1,4,0,6,3,11,12,7,8,2] [13] [] t213448 = true := by
  dsimp only [t213448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222944_ok]
  decide +kernel
def t213447 : CertTree := (.conflictDup 3 6 6 8)
theorem t213447_ok : checkTreeNode 11 72 14 [1,4,0,6,3,11,13,7,8,2] [12] [] t213447 = true := by
  decide +kernel
def t213446 : CertTree := (.conflictDup 1 3 7 10)
theorem t213446_ok : checkTreeNode 11 72 14 [1,4,13,6,3,11,0,7,8,2] [12] [] t213446 = true := by
  decide +kernel
def t213445 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t213445_ok : checkTreeNode 11 72 14 [1,4,0,6,3,11,0,7,8,2] [13,12] [] t213445 = true := by
  decide +kernel
def t213444 : CertTree := (.branch false t222942 [(2,t222943)])
theorem t213444_ok : checkTreeNode 11 72 14 [1,4,0,6,3,13,12,7,8,2] [11] [] t213444 = true := by
  dsimp only [t213444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222942_ok,t222943_ok]
  decide +kernel
def t213443 : CertTree := (.conflictDup 1 3 7 10)
theorem t213443_ok : checkTreeNode 11 72 14 [1,4,13,6,3,0,12,7,8,2] [11] [] t213443 = true := by
  decide +kernel
def t213442 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213442_ok : checkTreeNode 11 72 14 [1,4,0,6,3,0,12,7,8,2] [13,11] [] t213442 = true := by
  decide +kernel
def t213441 : CertTree := (.branch false t222940 [(2,t222941)])
theorem t213441_ok : checkTreeNode 11 72 14 [1,4,0,6,3,8,7,13,10,2] [] [] t213441 = true := by
  dsimp only [t213441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222940_ok,t222941_ok]
  decide +kernel
def t213440 : CertTree := (.conflictDup 0 3 4 7)
theorem t213440_ok : checkTreeNode 11 72 14 [1,4,13,6,3,8,7,0,10,2] [] [] t213440 = true := by
  decide +kernel
def t213439 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213439_ok : checkTreeNode 11 72 14 [1,4,0,6,3,8,7,0,10,2] [13] [] t213439 = true := by
  decide +kernel
def t213438 : CertTree := (.conflictDup 2 5 7 10)
theorem t213438_ok : checkTreeNode 11 72 14 [1,4,13,6,3,7,11,8,12,2] [] [] t213438 = true := by
  decide +kernel
def t213437 : CertTree := (.dual 13 [(1,p 0x3c618830c2)] [])
theorem t213437_ok : checkTreeNode 11 72 14 [1,4,0,6,3,7,11,8,12,2] [13] [] t213437 = true := by
  decide +kernel
def t213436 : CertTree := (.branch false t222938 [(2,t222939)])
theorem t213436_ok : checkTreeNode 11 72 14 [1,4,0,6,3,7,8,12,11,2] [] [] t213436 = true := by
  dsimp only [t213436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222938_ok,t222939_ok]
  decide +kernel
def t213435 : CertTree := (.conflictDup 1 4 7 9)
theorem t213435_ok : checkTreeNode 11 72 14 [1,4,13,6,3,7,8,11,12,2] [] [] t213435 = true := by
  decide +kernel
def t213434 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213434_ok : checkTreeNode 11 72 14 [1,4,0,6,3,7,8,11,12,2] [13] [] t213434 = true := by
  decide +kernel
def t194581 : CertTree := (.branch false t213464 [(2,t213465)])
theorem t194581_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,12,7,8,2] [] [] t194581 = true := by
  dsimp only [t194581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213464_ok,t213465_ok]
  decide +kernel
def t194580 : CertTree := (.conflictDup 0 3 7 10)
theorem t194580_ok : checkTreeNode 11 72 13 [1,4,12,11,3,6,0,7,8,2] [] [] t194580 = true := by
  decide +kernel
def t194579 : CertTree := (.branch false t213461 [(2,t213462),(6,t213463)])
theorem t194579_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,0,7,8,2] [12] [] t194579 = true := by
  dsimp only [t194579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213461_ok,t213462_ok,t213463_ok]
  decide +kernel
def t194578 : CertTree := (.conflictDup 3 6 7 10)
theorem t194578_ok : checkTreeNode 11 72 13 [1,4,0,12,3,6,7,11,8,2] [] [] t194578 = true := by
  decide +kernel
def t194577 : CertTree := (.conflictDup 1 3 4 7)
theorem t194577_ok : checkTreeNode 11 72 13 [1,4,12,0,3,6,7,11,8,2] [] [] t194577 = true := by
  decide +kernel
def t194576 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t194576_ok : checkTreeNode 11 72 13 [1,4,0,0,3,6,7,11,8,2] [12] [] t194576 = true := by
  decide +kernel
def t194575 : CertTree := (.conflictDup 3 6 7 9)
theorem t194575_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,7,12,8,2] [] [] t194575 = true := by
  decide +kernel
def t194574 : CertTree := (.conflictDup 1 3 4 7)
theorem t194574_ok : checkTreeNode 11 72 13 [1,4,12,11,3,6,7,0,8,2] [] [] t194574 = true := by
  decide +kernel
def t194573 : CertTree := (.dual 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] [])
theorem t194573_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,7,0,8,2] [12] [] t194573 = true := by
  decide +kernel
def t194572 : CertTree := (.advance 5 7 t213460)
theorem t194572_ok : checkTreeNode 11 72 13 [1,4,0,8,3,6,7,0,10,2] [] [] t194572 = true := by
  dsimp only [t194572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213460_ok]
  decide +kernel
def t194571 : CertTree := (.conflictDup 4 7 7 10)
theorem t194571_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,12,8,11,2] [] [] t194571 = true := by
  decide +kernel
def t194570 : CertTree := (.conflictDup 2 4 7 9)
theorem t194570_ok : checkTreeNode 11 72 13 [1,4,12,7,3,6,0,8,11,2] [] [] t194570 = true := by
  decide +kernel
def t194569 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t194569_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,0,8,11,2] [12] [] t194569 = true := by
  decide +kernel
def t194568 : CertTree := (.conflictDup 4 7 7 9)
theorem t194568_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,11,8,12,2] [] [] t194568 = true := by
  decide +kernel
def t194567 : CertTree := (.conflictDup 2 4 6 8)
theorem t194567_ok : checkTreeNode 11 72 13 [1,4,12,7,3,6,11,8,0,2] [] [] t194567 = true := by
  decide +kernel
def t194566 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t194566_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,11,8,0,2] [12] [] t194566 = true := by
  decide +kernel
def t194565 : CertTree := (.advance 8 10 t213459)
theorem t194565_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,8,12,11,2] [] [] t194565 = true := by
  dsimp only [t194565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213459_ok]
  decide +kernel
def t194564 : CertTree := (.conflictDup 0 3 4 7)
theorem t194564_ok : checkTreeNode 11 72 13 [1,4,12,7,3,6,8,0,11,2] [] [] t194564 = true := by
  decide +kernel
def t194563 : CertTree := (.dual 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] [])
theorem t194563_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,8,0,11,2] [12] [] t194563 = true := by
  decide +kernel
def t194562 : CertTree := (.conflictDup 5 7 8 10)
theorem t194562_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,8,11,12,2] [] [] t194562 = true := by
  decide +kernel
def t194561 : CertTree := (.conflictDup 2 4 6 8)
theorem t194561_ok : checkTreeNode 11 72 13 [1,4,12,7,3,6,8,11,0,2] [] [] t194561 = true := by
  decide +kernel
def t194560 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194560_ok : checkTreeNode 11 72 13 [1,4,0,7,3,6,8,11,0,2] [12] [] t194560 = true := by
  decide +kernel
def t194559 : CertTree := (.branch false t213456 [(3,t213457),(8,t213458)])
theorem t194559_ok : checkTreeNode 11 72 13 [1,4,7,0,3,6,10,8,0,2] [] [] t194559 = true := by
  dsimp only [t194559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213456_ok,t213457_ok,t213458_ok]
  decide +kernel
def t194558 : CertTree := (.branch false t213453 [(3,t213454),(8,t213455)])
theorem t194558_ok : checkTreeNode 11 72 13 [1,4,7,0,3,6,8,10,0,2] [] [] t194558 = true := by
  dsimp only [t194558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213453_ok,t213454_ok,t213455_ok]
  decide +kernel
def t194557 : CertTree := (.conflictDup 4 6 7 9)
theorem t194557_ok : checkTreeNode 11 72 13 [1,4,0,6,3,12,11,7,8,2] [] [] t194557 = true := by
  decide +kernel
def t194556 : CertTree := (.conflictDup 0 3 7 10)
theorem t194556_ok : checkTreeNode 11 72 13 [1,4,12,6,3,0,11,7,8,2] [] [] t194556 = true := by
  decide +kernel
def t194555 : CertTree := (.branch false t213450 [(2,t213451),(5,t213452)])
theorem t194555_ok : checkTreeNode 11 72 13 [1,4,0,6,3,0,11,7,8,2] [12] [] t194555 = true := by
  dsimp only [t194555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213450_ok,t213451_ok,t213452_ok]
  decide +kernel
def t194554 : CertTree := (.branch false t213448 [(2,t213449)])
theorem t194554_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,12,7,8,2] [] [] t194554 = true := by
  dsimp only [t194554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213448_ok,t213449_ok]
  decide +kernel
def t194553 : CertTree := (.conflictDup 0 3 7 10)
theorem t194553_ok : checkTreeNode 11 72 13 [1,4,12,6,3,11,0,7,8,2] [] [] t194553 = true := by
  decide +kernel
def t194552 : CertTree := (.branch false t213445 [(2,t213446),(6,t213447)])
theorem t194552_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,0,7,8,2] [12] [] t194552 = true := by
  dsimp only [t194552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213445_ok,t213446_ok,t213447_ok]
  decide +kernel
def t194551 : CertTree := (.branch false t213442 [(2,t213443),(5,t213444)])
theorem t194551_ok : checkTreeNode 11 72 13 [1,4,0,6,3,0,12,7,8,2] [11] [] t194551 = true := by
  dsimp only [t194551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213442_ok,t213443_ok,t213444_ok]
  decide +kernel
def t194550 : CertTree := (.conflictDup 4 6 7 9)
theorem t194550_ok : checkTreeNode 11 72 13 [1,4,0,6,3,12,0,7,8,2] [11] [] t194550 = true := by
  decide +kernel
def t194549 : CertTree := (.conflictDup 0 3 7 10)
theorem t194549_ok : checkTreeNode 11 72 13 [1,4,12,6,3,0,0,7,8,2] [11] [] t194549 = true := by
  decide +kernel
def t194548 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t194548_ok : checkTreeNode 11 72 13 [1,4,0,6,3,0,0,7,8,2] [12,11] [] t194548 = true := by
  decide +kernel
def t194547 : CertTree := (.conflictDup 3 6 7 10)
theorem t194547_ok : checkTreeNode 11 72 13 [1,4,0,6,3,12,7,11,8,2] [] [] t194547 = true := by
  decide +kernel
def t194546 : CertTree := (.conflictDup 2 5 7 10)
theorem t194546_ok : checkTreeNode 11 72 13 [1,4,12,6,3,0,7,11,8,2] [] [] t194546 = true := by
  decide +kernel
def t194545 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194545_ok : checkTreeNode 11 72 13 [1,4,0,6,3,0,7,11,8,2] [12] [] t194545 = true := by
  decide +kernel
def t194544 : CertTree := (.conflictDup 3 6 7 9)
theorem t194544_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,7,12,8,2] [] [] t194544 = true := by
  decide +kernel
def t194543 : CertTree := (.conflictDup 2 4 5 7)
theorem t194543_ok : checkTreeNode 11 72 13 [1,4,12,6,3,11,7,0,8,2] [] [] t194543 = true := by
  decide +kernel
def t194542 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t194542_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,7,0,8,2] [12] [] t194542 = true := by
  decide +kernel
def t194541 : CertTree := (.conflictDup 0 4 7 10)
theorem t194541_ok : checkTreeNode 11 72 13 [1,4,11,6,3,0,7,12,8,2] [] [] t194541 = true := by
  decide +kernel
def t194540 : CertTree := (.conflictDup 0 4 4 7)
theorem t194540_ok : checkTreeNode 11 72 13 [1,4,11,6,3,12,7,0,8,2] [] [] t194540 = true := by
  decide +kernel
def t194539 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194539_ok : checkTreeNode 11 72 13 [1,4,11,6,3,0,7,0,8,2] [12] [] t194539 = true := by
  decide +kernel
def t194538 : CertTree := (.branch false t213439 [(2,t213440),(7,t213441)])
theorem t194538_ok : checkTreeNode 11 72 13 [1,4,0,6,3,8,7,0,10,2] [] [] t194538 = true := by
  dsimp only [t194538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213439_ok,t213440_ok,t213441_ok]
  decide +kernel
def t194537 : CertTree := (.conflictDup 5 7 7 9)
theorem t194537_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,12,8,11,2] [] [] t194537 = true := by
  decide +kernel
def t194536 : CertTree := (.conflictDup 2 5 7 10)
theorem t194536_ok : checkTreeNode 11 72 13 [1,4,12,6,3,7,0,8,11,2] [] [] t194536 = true := by
  decide +kernel
def t194535 : CertTree := (.dual 10002 [(370,p 0xa92730839441c834618830c2),(618,p 0xa90730739439c82c518828c2),(987,p 0x39ce)] [])
theorem t194535_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,0,8,11,2] [12] [] t194535 = true := by
  decide +kernel
def t194534 : CertTree := (.branch false t213437 [(2,t213438)])
theorem t194534_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,11,8,12,2] [] [] t194534 = true := by
  dsimp only [t194534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213437_ok,t213438_ok]
  decide +kernel
def t194533 : CertTree := (.conflictDup 0 5 5 8)
theorem t194533_ok : checkTreeNode 11 72 13 [1,4,12,6,3,7,11,8,0,2] [] [] t194533 = true := by
  decide +kernel
def t194532 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t194532_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,11,8,0,2] [12] [] t194532 = true := by
  decide +kernel
def t194531 : CertTree := (.advance 8 10 t213436)
theorem t194531_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,8,12,11,2] [] [] t194531 = true := by
  dsimp only [t194531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213436_ok]
  decide +kernel
def t194530 : CertTree := (.conflictDup 2 4 4 7)
theorem t194530_ok : checkTreeNode 11 72 13 [1,4,12,6,3,7,8,0,11,2] [] [] t194530 = true := by
  decide +kernel
def t194529 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t194529_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,8,0,11,2] [12] [] t194529 = true := by
  decide +kernel
def t194528 : CertTree := (.branch false t213434 [(2,t213435)])
theorem t194528_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,8,11,12,2] [] [] t194528 = true := by
  dsimp only [t194528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213434_ok,t213435_ok]
  decide +kernel
def t194527 : CertTree := (.conflictDup 0 5 5 8)
theorem t194527_ok : checkTreeNode 11 72 13 [1,4,12,6,3,7,8,11,0,2] [] [] t194527 = true := by
  decide +kernel
def t194526 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194526_ok : checkTreeNode 11 72 13 [1,4,0,6,3,7,8,11,0,2] [12] [] t194526 = true := by
  decide +kernel
def t165763 : CertTree := (.conflictDup 5 7 7 10)
theorem t165763_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,11,7,8,2] [] [] t165763 = true := by
  decide +kernel
def t165762 : CertTree := (.branch false t194579 [(2,t194580),(6,t194581)])
theorem t165762_ok : checkTreeNode 11 72 12 [1,4,0,11,3,6,0,7,8,2] [] [] t165762 = true := by
  dsimp only [t165762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194579_ok,t194580_ok,t194581_ok]
  decide +kernel
def t165761 : CertTree := (.conflictDup 1 3 7 9)
theorem t165761_ok : checkTreeNode 11 72 12 [1,4,11,0,3,6,0,7,8,2] [] [] t165761 = true := by
  decide +kernel
def t165760 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t165760_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,0,7,8,2] [11] [] t165760 = true := by
  decide +kernel
def t165759 : CertTree := (.conflictDup 3 5 8 10)
theorem t165759_ok : checkTreeNode 11 72 12 [1,4,0,10,3,6,8,7,11,2] [] [] t165759 = true := by
  decide +kernel
def t165758 : CertTree := (.conflictDup 1 3 6 8)
theorem t165758_ok : checkTreeNode 11 72 12 [1,4,11,10,3,6,8,7,0,2] [] [] t165758 = true := by
  decide +kernel
def t165757 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165757_ok : checkTreeNode 11 72 12 [1,4,0,10,3,6,8,7,0,2] [11] [] t165757 = true := by
  decide +kernel
def t165756 : CertTree := (.conflictDup 0 3 8 10)
theorem t165756_ok : checkTreeNode 11 72 12 [1,4,8,0,3,6,10,7,11,2] [] [] t165756 = true := by
  decide +kernel
def t165755 : CertTree := (.conflictDup 1 4 5 8)
theorem t165755_ok : checkTreeNode 11 72 12 [1,4,8,11,3,6,10,7,0,2] [] [] t165755 = true := by
  decide +kernel
def t165754 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t165754_ok : checkTreeNode 11 72 12 [1,4,8,0,3,6,10,7,0,2] [11] [] t165754 = true := by
  decide +kernel
def t165753 : CertTree := (.branch false t194576 [(2,t194577),(3,t194578)])
theorem t165753_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,7,11,8,2] [] [] t165753 = true := by
  dsimp only [t165753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194576_ok,t194577_ok,t194578_ok]
  decide +kernel
def t165752 : CertTree := (.branch false t194573 [(2,t194574),(7,t194575)])
theorem t165752_ok : checkTreeNode 11 72 12 [1,4,0,11,3,6,7,0,8,2] [] [] t165752 = true := by
  dsimp only [t165752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194573_ok,t194574_ok,t194575_ok]
  decide +kernel
def t165751 : CertTree := (.conflictDup 0 3 4 7)
theorem t165751_ok : checkTreeNode 11 72 12 [1,4,11,0,3,6,7,0,8,2] [] [] t165751 = true := by
  decide +kernel
def t165750 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t165750_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,7,0,8,2] [11] [] t165750 = true := by
  decide +kernel
def t165749 : CertTree := (.conflictDup 3 6 7 10)
theorem t165749_ok : checkTreeNode 11 72 12 [1,4,0,11,3,6,7,8,10,2] [] [] t165749 = true := by
  decide +kernel
def t165748 : CertTree := (.conflictDup 1 3 6 8)
theorem t165748_ok : checkTreeNode 11 72 12 [1,4,11,0,3,6,7,8,10,2] [] [] t165748 = true := by
  decide +kernel
def t165747 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t165747_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,7,8,10,2] [11] [] t165747 = true := by
  decide +kernel
def t165746 : CertTree := (.advance 8 10 t194572)
theorem t165746_ok : checkTreeNode 11 72 12 [1,4,0,8,3,6,7,0,10,2] [] [] t165746 = true := by
  dsimp only [t165746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194572_ok]
  decide +kernel
def t165745 : CertTree := (.branch false t194569 [(2,t194570),(6,t194571)])
theorem t165745_ok : checkTreeNode 11 72 12 [1,4,0,7,3,6,0,8,11,2] [] [] t165745 = true := by
  dsimp only [t165745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194569_ok,t194570_ok,t194571_ok]
  decide +kernel
def t165744 : CertTree := (.branch false t194566 [(2,t194567),(8,t194568)])
theorem t165744_ok : checkTreeNode 11 72 12 [1,4,0,7,3,6,11,8,0,2] [] [] t165744 = true := by
  dsimp only [t165744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194566_ok,t194567_ok,t194568_ok]
  decide +kernel
def t165743 : CertTree := (.conflictDup 0 3 3 6)
theorem t165743_ok : checkTreeNode 11 72 12 [1,4,11,7,3,6,0,8,0,2] [] [] t165743 = true := by
  decide +kernel
def t165742 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t165742_ok : checkTreeNode 11 72 12 [1,4,0,7,3,6,0,8,0,2] [11] [] t165742 = true := by
  decide +kernel
def t165741 : CertTree := (.branch false t194563 [(2,t194564),(7,t194565)])
theorem t165741_ok : checkTreeNode 11 72 12 [1,4,0,7,3,6,8,0,11,2] [] [] t165741 = true := by
  dsimp only [t165741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194563_ok,t194564_ok,t194565_ok]
  decide +kernel
def t165740 : CertTree := (.branch false t194560 [(2,t194561),(8,t194562)])
theorem t165740_ok : checkTreeNode 11 72 12 [1,4,0,7,3,6,8,11,0,2] [] [] t165740 = true := by
  dsimp only [t165740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194560_ok,t194561_ok,t194562_ok]
  decide +kernel
def t165739 : CertTree := (.conflictDup 0 3 3 6)
theorem t165739_ok : checkTreeNode 11 72 12 [1,4,11,7,3,6,8,0,0,2] [] [] t165739 = true := by
  decide +kernel
def t165738 : CertTree := (.dual 9998 [(571,p 0x2aa94838a418520a34618830c2),(858,p 0x2a52101c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t165738_ok : checkTreeNode 11 72 12 [1,4,0,7,3,6,8,0,0,2] [11] [] t165738 = true := by
  decide +kernel
def t165737 : CertTree := (.advance 0 3 t194559)
theorem t165737_ok : checkTreeNode 11 72 12 [1,4,7,0,3,6,10,8,0,2] [] [] t165737 = true := by
  dsimp only [t165737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194559_ok]
  decide +kernel
def t165736 : CertTree := (.advance 0 3 t194558)
theorem t165736_ok : checkTreeNode 11 72 12 [1,4,7,0,3,6,8,10,0,2] [] [] t165736 = true := by
  dsimp only [t165736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194558_ok]
  decide +kernel
def t165735 : CertTree := (.branch false t194555 [(2,t194556),(5,t194557)])
theorem t165735_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,11,7,8,2] [] [] t165735 = true := by
  dsimp only [t165735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194555_ok,t194556_ok,t194557_ok]
  decide +kernel
def t165734 : CertTree := (.branch false t194552 [(2,t194553),(6,t194554)])
theorem t165734_ok : checkTreeNode 11 72 12 [1,4,0,6,3,11,0,7,8,2] [] [] t165734 = true := by
  dsimp only [t165734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194552_ok,t194553_ok,t194554_ok]
  decide +kernel
def t165733 : CertTree := (.conflictDup 2 4 7 10)
theorem t165733_ok : checkTreeNode 11 72 12 [1,4,11,6,3,0,0,7,8,2] [] [] t165733 = true := by
  decide +kernel
def t165732 : CertTree := (.branch false t194548 [(2,t194549),(5,t194550),(6,t194551)])
theorem t165732_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,0,7,8,2] [11] [] t165732 = true := by
  dsimp only [t165732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194548_ok,t194549_ok,t194550_ok,t194551_ok]
  decide +kernel
def t165731 : CertTree := (.conflictDup 5 7 7 10)
theorem t165731_ok : checkTreeNode 11 72 12 [1,4,0,6,3,11,8,7,10,2] [] [] t165731 = true := by
  decide +kernel
def t165730 : CertTree := (.conflictDup 2 4 7 9)
theorem t165730_ok : checkTreeNode 11 72 12 [1,4,11,6,3,0,8,7,10,2] [] [] t165730 = true := by
  decide +kernel
def t165729 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t165729_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,8,7,10,2] [11] [] t165729 = true := by
  decide +kernel
def t165728 : CertTree := (.conflictDup 4 6 8 10)
theorem t165728_ok : checkTreeNode 11 72 12 [1,4,0,6,3,10,8,7,11,2] [] [] t165728 = true := by
  decide +kernel
def t165727 : CertTree := (.conflictDup 1 3 6 8)
theorem t165727_ok : checkTreeNode 11 72 12 [1,4,11,6,3,10,8,7,0,2] [] [] t165727 = true := by
  decide +kernel
def t165726 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165726_ok : checkTreeNode 11 72 12 [1,4,0,6,3,10,8,7,0,2] [11] [] t165726 = true := by
  decide +kernel
def t165725 : CertTree := (.branch false t194545 [(2,t194546),(5,t194547)])
theorem t165725_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,7,11,8,2] [] [] t165725 = true := by
  dsimp only [t165725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194545_ok,t194546_ok,t194547_ok]
  decide +kernel
def t165724 : CertTree := (.branch false t194542 [(2,t194543),(7,t194544)])
theorem t165724_ok : checkTreeNode 11 72 12 [1,4,0,6,3,11,7,0,8,2] [] [] t165724 = true := by
  dsimp only [t165724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194542_ok,t194543_ok,t194544_ok]
  decide +kernel
def t165723 : CertTree := (.branch false t194539 [(5,t194540),(7,t194541)])
theorem t165723_ok : checkTreeNode 11 72 12 [1,4,11,6,3,0,7,0,8,2] [] [] t165723 = true := by
  dsimp only [t165723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194539_ok,t194540_ok,t194541_ok]
  decide +kernel
def t165722 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t165722_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,7,0,8,2] [11] [] t165722 = true := by
  decide +kernel
def t165721 : CertTree := (.conflictDup 3 6 7 10)
theorem t165721_ok : checkTreeNode 11 72 12 [1,4,0,6,3,11,7,8,10,2] [] [] t165721 = true := by
  decide +kernel
def t165720 : CertTree := (.conflictDup 2 5 7 10)
theorem t165720_ok : checkTreeNode 11 72 12 [1,4,11,6,3,0,7,8,10,2] [] [] t165720 = true := by
  decide +kernel
def t165719 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t165719_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,7,8,10,2] [11] [] t165719 = true := by
  decide +kernel
def t165718 : CertTree := (.conflictDup 4 6 8 10)
theorem t165718_ok : checkTreeNode 11 72 12 [1,4,0,6,3,10,7,8,11,2] [] [] t165718 = true := by
  decide +kernel
def t165717 : CertTree := (.conflictDup 1 3 6 8)
theorem t165717_ok : checkTreeNode 11 72 12 [1,4,11,6,3,10,7,8,0,2] [] [] t165717 = true := by
  decide +kernel
def t165716 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165716_ok : checkTreeNode 11 72 12 [1,4,0,6,3,10,7,8,0,2] [11] [] t165716 = true := by
  decide +kernel
def t165715 : CertTree := (.advance 8 10 t194538)
theorem t165715_ok : checkTreeNode 11 72 12 [1,4,0,6,3,8,7,0,10,2] [] [] t165715 = true := by
  dsimp only [t165715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194538_ok]
  decide +kernel
def t165714 : CertTree := (.branch false t194535 [(2,t194536),(6,t194537)])
theorem t165714_ok : checkTreeNode 11 72 12 [1,4,0,6,3,7,0,8,11,2] [] [] t165714 = true := by
  dsimp only [t165714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194535_ok,t194536_ok,t194537_ok]
  decide +kernel
def t165713 : CertTree := (.branch false t194532 [(2,t194533),(8,t194534)])
theorem t165713_ok : checkTreeNode 11 72 12 [1,4,0,6,3,7,11,8,0,2] [] [] t165713 = true := by
  dsimp only [t165713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194532_ok,t194533_ok,t194534_ok]
  decide +kernel
def t165712 : CertTree := (.conflictDup 0 3 3 6)
theorem t165712_ok : checkTreeNode 11 72 12 [1,4,11,6,3,7,0,8,0,2] [] [] t165712 = true := by
  decide +kernel
def t165711 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t165711_ok : checkTreeNode 11 72 12 [1,4,0,6,3,7,0,8,0,2] [11] [] t165711 = true := by
  decide +kernel
def t165710 : CertTree := (.branch false t194529 [(2,t194530),(7,t194531)])
theorem t165710_ok : checkTreeNode 11 72 12 [1,4,0,6,3,7,8,0,11,2] [] [] t165710 = true := by
  dsimp only [t165710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194529_ok,t194530_ok,t194531_ok]
  decide +kernel
def t165709 : CertTree := (.branch false t194526 [(2,t194527),(8,t194528)])
theorem t165709_ok : checkTreeNode 11 72 12 [1,4,0,6,3,7,8,11,0,2] [] [] t165709 = true := by
  dsimp only [t165709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194526_ok,t194527_ok,t194528_ok]
  decide +kernel
def t165708 : CertTree := (.conflictDup 1 3 5 7)
theorem t165708_ok : checkTreeNode 11 72 12 [1,4,11,6,3,7,8,0,0,2] [] [] t165708 = true := by
  decide +kernel
def t165707 : CertTree := (.dual 10002 [(370,p 0x5552907128308414420834618830c2),(618,p 0x1554a41c420c2c518828c2),(308,p 0x2a4a10),(741,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t165707_ok : checkTreeNode 11 72 12 [1,4,0,6,3,7,8,0,0,2] [11] [] t165707 = true := by
  decide +kernel
def t129173 : CertTree := (.branch false t165760 [(2,t165761),(3,t165762),(6,t165763)])
theorem t129173_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,0,7,8,2] [] [] t129173 = true := by
  dsimp only [t129173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165760_ok,t165761_ok,t165762_ok,t165763_ok]
  decide +kernel
def t129172 : CertTree := (.conflictDup 4 7 7 9)
theorem t129172_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,8,7,10,2] [] [] t129172 = true := by
  decide +kernel
def t129171 : CertTree := (.branch false t165757 [(2,t165758),(8,t165759)])
theorem t129171_ok : checkTreeNode 11 72 11 [1,4,0,10,3,6,8,7,0,2] [] [] t129171 = true := by
  dsimp only [t129171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165757_ok,t165758_ok,t165759_ok]
  decide +kernel
def t129170 : CertTree := (.conflictDup 0 3 6 8)
theorem t129170_ok : checkTreeNode 11 72 11 [1,4,10,0,3,6,8,7,0,2] [] [] t129170 = true := by
  decide +kernel
def t129169 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129169_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,8,7,0,2] [10] [] t129169 = true := by
  decide +kernel
def t129168 : CertTree := (.conflictDup 3 6 7 9)
theorem t129168_ok : checkTreeNode 11 72 11 [1,4,0,8,3,6,0,7,10,2] [] [] t129168 = true := by
  decide +kernel
def t129167 : CertTree := (.conflictDup 3 6 6 8)
theorem t129167_ok : checkTreeNode 11 72 11 [1,4,0,8,3,6,10,7,0,2] [] [] t129167 = true := by
  decide +kernel
def t129166 : CertTree := (.dual 4 [(1,p 0x2a525044739839ca)] [])
theorem t129166_ok : checkTreeNode 11 72 11 [1,4,10,8,3,6,0,7,0,2] [] [] t129166 = true := by
  decide +kernel
def t129165 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t129165_ok : checkTreeNode 11 72 11 [1,4,0,8,3,6,0,7,0,2] [10] [] t129165 = true := by
  decide +kernel
def t129164 : CertTree := (.conflictDup 1 3 8 10)
theorem t129164_ok : checkTreeNode 11 72 11 [1,4,8,0,3,6,0,7,10,2] [] [] t129164 = true := by
  decide +kernel
def t129163 : CertTree := (.branch false t165754 [(3,t165755),(8,t165756)])
theorem t129163_ok : checkTreeNode 11 72 11 [1,4,8,0,3,6,10,7,0,2] [] [] t129163 = true := by
  dsimp only [t129163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165754_ok,t165755_ok,t165756_ok]
  decide +kernel
def t129162 : CertTree := (.conflictDup 0 3 3 5)
theorem t129162_ok : checkTreeNode 11 72 11 [1,4,8,10,3,6,0,7,0,2] [] [] t129162 = true := by
  decide +kernel
def t129161 : CertTree := (.dual 5000 [(238,p 0x54a4a0990730839478c41862083102),(1905,p 0x14948739c2108)] [])
theorem t129161_ok : checkTreeNode 11 72 11 [1,4,8,0,3,6,0,7,0,2] [10] [] t129161 = true := by
  decide +kernel
def t129160 : CertTree := (.branch false t165750 [(2,t165751),(3,t165752),(7,t165753)])
theorem t129160_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,7,0,8,2] [] [] t129160 = true := by
  dsimp only [t129160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165750_ok,t165751_ok,t165752_ok,t165753_ok]
  decide +kernel
def t129159 : CertTree := (.branch false t165747 [(2,t165748),(3,t165749)])
theorem t129159_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,7,8,10,2] [] [] t129159 = true := by
  dsimp only [t129159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165747_ok,t165748_ok,t165749_ok]
  decide +kernel
def t129158 : CertTree := (.conflictDup 3 5 5 7)
theorem t129158_ok : checkTreeNode 11 72 11 [1,4,0,10,3,6,7,8,0,2] [] [] t129158 = true := by
  decide +kernel
def t129157 : CertTree := (.conflictDup 0 3 6 8)
theorem t129157_ok : checkTreeNode 11 72 11 [1,4,10,0,3,6,7,8,0,2] [] [] t129157 = true := by
  decide +kernel
def t129156 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129156_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,7,8,0,2] [10] [] t129156 = true := by
  decide +kernel
def t129155 : CertTree := (.advance 3 5 t165746)
theorem t129155_ok : checkTreeNode 11 72 11 [1,4,0,8,3,6,7,0,10,2] [] [] t129155 = true := by
  dsimp only [t129155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165746_ok]
  decide +kernel
def t129154 : CertTree := (.conflictDup 3 6 6 8)
theorem t129154_ok : checkTreeNode 11 72 11 [1,4,0,8,3,6,7,10,0,2] [] [] t129154 = true := by
  decide +kernel
def t129153 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t129153_ok : checkTreeNode 11 72 11 [1,4,10,8,3,6,7,0,0,2] [] [] t129153 = true := by
  decide +kernel
def t129152 : CertTree := (.dual 10005 [(556,p 0x555290714830841442083c618830c2),(2777,p 0x54842018c6)] [])
theorem t129152_ok : checkTreeNode 11 72 11 [1,4,0,8,3,6,7,0,0,2] [10] [] t129152 = true := by
  decide +kernel
def t129151 : CertTree := (.branch false t165742 [(2,t165743),(6,t165744),(8,t165745)])
theorem t129151_ok : checkTreeNode 11 72 11 [1,4,0,7,3,6,0,8,0,2] [] [] t129151 = true := by
  dsimp only [t129151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165742_ok,t165743_ok,t165744_ok,t165745_ok]
  decide +kernel
def t129150 : CertTree := (.branch false t165738 [(2,t165739),(7,t165740),(8,t165741)])
theorem t129150_ok : checkTreeNode 11 72 11 [1,4,0,7,3,6,8,0,0,2] [] [] t129150 = true := by
  dsimp only [t129150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165738_ok,t165739_ok,t165740_ok,t165741_ok]
  decide +kernel
def t129149 : CertTree := (.conflictDup 0 3 8 10)
theorem t129149_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,0,8,10,2] [] [] t129149 = true := by
  decide +kernel
def t129148 : CertTree := (.advance 1 3 t165737)
theorem t129148_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,10,8,0,2] [] [] t129148 = true := by
  dsimp only [t129148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165737_ok]
  decide +kernel
def t129147 : CertTree := (.dual 20 [(2,p 0x54a4a0890730839439c8),(3,p 0x1529281e39cc)] [])
theorem t129147_ok : checkTreeNode 11 72 11 [1,4,7,10,3,6,0,8,0,2] [] [] t129147 = true := by
  decide +kernel
def t129146 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t129146_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,0,8,0,2] [10] [] t129146 = true := by
  decide +kernel
def t129145 : CertTree := (.conflictDup 0 3 8 10)
theorem t129145_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,8,0,10,2] [] [] t129145 = true := by
  decide +kernel
def t129144 : CertTree := (.advance 1 3 t165736)
theorem t129144_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,8,10,0,2] [] [] t129144 = true := by
  dsimp only [t129144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165736_ok]
  decide +kernel
def t129143 : CertTree := (.conflictDup 2 4 4 7)
theorem t129143_ok : checkTreeNode 11 72 11 [1,4,7,10,3,6,8,0,0,2] [] [] t129143 = true := by
  decide +kernel
def t129142 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t129142_ok : checkTreeNode 11 72 11 [1,4,7,0,3,6,8,0,0,2] [10] [] t129142 = true := by
  decide +kernel
def t129141 : CertTree := (.branch false t165732 [(2,t165733),(5,t165734),(6,t165735)])
theorem t129141_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,0,7,8,2] [] [] t129141 = true := by
  dsimp only [t129141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165732_ok,t165733_ok,t165734_ok,t165735_ok]
  decide +kernel
def t129140 : CertTree := (.branch false t165729 [(2,t165730),(5,t165731)])
theorem t129140_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,8,7,10,2] [] [] t129140 = true := by
  dsimp only [t129140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165729_ok,t165730_ok,t165731_ok]
  decide +kernel
def t129139 : CertTree := (.branch false t165726 [(2,t165727),(8,t165728)])
theorem t129139_ok : checkTreeNode 11 72 11 [1,4,0,6,3,10,8,7,0,2] [] [] t129139 = true := by
  dsimp only [t129139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165726_ok,t165727_ok,t165728_ok]
  decide +kernel
def t129138 : CertTree := (.conflictDup 0 3 6 8)
theorem t129138_ok : checkTreeNode 11 72 11 [1,4,10,6,3,0,8,7,0,2] [] [] t129138 = true := by
  decide +kernel
def t129137 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t129137_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,8,7,0,2] [10] [] t129137 = true := by
  decide +kernel
def t129136 : CertTree := (.conflictDup 3 6 7 9)
theorem t129136_ok : checkTreeNode 11 72 11 [1,4,0,6,3,8,0,7,10,2] [] [] t129136 = true := by
  decide +kernel
def t129135 : CertTree := (.conflictDup 3 6 6 8)
theorem t129135_ok : checkTreeNode 11 72 11 [1,4,0,6,3,8,10,7,0,2] [] [] t129135 = true := by
  decide +kernel
def t129134 : CertTree := (.dual 20 [(2,p 0x54a4a0890730839439c8),(3,p 0x1529281e39cc)] [])
theorem t129134_ok : checkTreeNode 11 72 11 [1,4,10,6,3,8,0,7,0,2] [] [] t129134 = true := by
  decide +kernel
def t129133 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t129133_ok : checkTreeNode 11 72 11 [1,4,0,6,3,8,0,7,0,2] [10] [] t129133 = true := by
  decide +kernel
def t129132 : CertTree := (.branch false t165722 [(2,t165723),(5,t165724),(7,t165725)])
theorem t129132_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,7,0,8,2] [] [] t129132 = true := by
  dsimp only [t129132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165722_ok,t165723_ok,t165724_ok,t165725_ok]
  decide +kernel
def t129131 : CertTree := (.branch false t165719 [(2,t165720),(5,t165721)])
theorem t129131_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,7,8,10,2] [] [] t129131 = true := by
  dsimp only [t129131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165719_ok,t165720_ok,t165721_ok]
  decide +kernel
def t129130 : CertTree := (.branch false t165716 [(2,t165717),(8,t165718)])
theorem t129130_ok : checkTreeNode 11 72 11 [1,4,0,6,3,10,7,8,0,2] [] [] t129130 = true := by
  dsimp only [t129130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165716_ok,t165717_ok,t165718_ok]
  decide +kernel
def t129129 : CertTree := (.conflictDup 0 3 6 8)
theorem t129129_ok : checkTreeNode 11 72 11 [1,4,10,6,3,0,7,8,0,2] [] [] t129129 = true := by
  decide +kernel
def t129128 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t129128_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,7,8,0,2] [10] [] t129128 = true := by
  decide +kernel
def t129127 : CertTree := (.advance 4 6 t165715)
theorem t129127_ok : checkTreeNode 11 72 11 [1,4,0,6,3,8,7,0,10,2] [] [] t129127 = true := by
  dsimp only [t129127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165715_ok]
  decide +kernel
def t129126 : CertTree := (.conflictDup 3 6 6 8)
theorem t129126_ok : checkTreeNode 11 72 11 [1,4,0,6,3,8,7,10,0,2] [] [] t129126 = true := by
  decide +kernel
def t129125 : CertTree := (.conflictDup 0 3 5 7)
theorem t129125_ok : checkTreeNode 11 72 11 [1,4,10,6,3,8,7,0,0,2] [] [] t129125 = true := by
  decide +kernel
def t129124 : CertTree := (.dual 10005 [(556,p 0x555290714830841442083c618830c2),(2777,p 0x54842018c6)] [])
theorem t129124_ok : checkTreeNode 11 72 11 [1,4,0,6,3,8,7,0,0,2] [10] [] t129124 = true := by
  decide +kernel
def t129123 : CertTree := (.branch false t165711 [(2,t165712),(6,t165713),(8,t165714)])
theorem t129123_ok : checkTreeNode 11 72 11 [1,4,0,6,3,7,0,8,0,2] [] [] t129123 = true := by
  dsimp only [t129123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165711_ok,t165712_ok,t165713_ok,t165714_ok]
  decide +kernel
def t129122 : CertTree := (.branch false t165707 [(2,t165708),(7,t165709),(8,t165710)])
theorem t129122_ok : checkTreeNode 11 72 11 [1,4,0,6,3,7,8,0,0,2] [] [] t129122 = true := by
  dsimp only [t129122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165707_ok,t165708_ok,t165709_ok,t165710_ok]
  decide +kernel
def t89600 : CertTree := (.advance 8 10 t129173)
theorem t89600_ok : checkTreeNode 11 72 10 [1,4,0,0,3,6,0,7,8,2] [] [] t89600 = true := by
  dsimp only [t89600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129173_ok]
  decide +kernel
def t89599 : CertTree := (.branch false t129169 [(2,t129170),(3,t129171),(8,t129172)])
theorem t89599_ok : checkTreeNode 11 72 10 [1,4,0,0,3,6,8,7,0,2] [] [] t89599 = true := by
  dsimp only [t89599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129169_ok,t129170_ok,t129171_ok,t129172_ok]
  decide +kernel
def t89598 : CertTree := (.branch false t129165 [(2,t129166),(6,t129167),(8,t129168)])
theorem t89598_ok : checkTreeNode 11 72 10 [1,4,0,8,3,6,0,7,0,2] [] [] t89598 = true := by
  dsimp only [t89598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129165_ok,t129166_ok,t129167_ok,t129168_ok]
  decide +kernel
def t89597 : CertTree := (.branch false t129161 [(3,t129162),(6,t129163),(8,t129164)])
theorem t89597_ok : checkTreeNode 11 72 10 [1,4,8,0,3,6,0,7,0,2] [] [] t89597 = true := by
  dsimp only [t89597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129161_ok,t129162_ok,t129163_ok,t129164_ok]
  decide +kernel
def t89596 : CertTree := (.advance 8 10 t129160)
theorem t89596_ok : checkTreeNode 11 72 10 [1,4,0,0,3,6,7,0,8,2] [] [] t89596 = true := by
  dsimp only [t89596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129160_ok]
  decide +kernel
def t89595 : CertTree := (.branch false t129156 [(2,t129157),(3,t129158),(8,t129159)])
theorem t89595_ok : checkTreeNode 11 72 10 [1,4,0,0,3,6,7,8,0,2] [] [] t89595 = true := by
  dsimp only [t89595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129156_ok,t129157_ok,t129158_ok,t129159_ok]
  decide +kernel
def t89594 : CertTree := (.branch false t129152 [(2,t129153),(7,t129154),(8,t129155)])
theorem t89594_ok : checkTreeNode 11 72 10 [1,4,0,8,3,6,7,0,0,2] [] [] t89594 = true := by
  dsimp only [t89594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129152_ok,t129153_ok,t129154_ok,t129155_ok]
  decide +kernel
def t89593 : CertTree := (.advance 3 5 t129151)
theorem t89593_ok : checkTreeNode 11 72 10 [1,4,0,7,3,6,0,8,0,2] [] [] t89593 = true := by
  dsimp only [t89593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129151_ok]
  decide +kernel
def t89592 : CertTree := (.advance 3 5 t129150)
theorem t89592_ok : checkTreeNode 11 72 10 [1,4,0,7,3,6,8,0,0,2] [] [] t89592 = true := by
  dsimp only [t89592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129150_ok]
  decide +kernel
def t89591 : CertTree := (.branch false t129146 [(3,t129147),(6,t129148),(8,t129149)])
theorem t89591_ok : checkTreeNode 11 72 10 [1,4,7,0,3,6,0,8,0,2] [] [] t89591 = true := by
  dsimp only [t89591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129146_ok,t129147_ok,t129148_ok,t129149_ok]
  decide +kernel
def t89590 : CertTree := (.branch false t129142 [(3,t129143),(7,t129144),(8,t129145)])
theorem t89590_ok : checkTreeNode 11 72 10 [1,4,7,0,3,6,8,0,0,2] [] [] t89590 = true := by
  dsimp only [t89590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129142_ok,t129143_ok,t129144_ok,t129145_ok]
  decide +kernel
def t89589 : CertTree := (.advance 8 10 t129141)
theorem t89589_ok : checkTreeNode 11 72 10 [1,4,0,6,3,0,0,7,8,2] [] [] t89589 = true := by
  dsimp only [t89589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129141_ok]
  decide +kernel
def t89588 : CertTree := (.branch false t129137 [(2,t129138),(5,t129139),(8,t129140)])
theorem t89588_ok : checkTreeNode 11 72 10 [1,4,0,6,3,0,8,7,0,2] [] [] t89588 = true := by
  dsimp only [t89588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129137_ok,t129138_ok,t129139_ok,t129140_ok]
  decide +kernel
def t89587 : CertTree := (.branch false t129133 [(2,t129134),(6,t129135),(8,t129136)])
theorem t89587_ok : checkTreeNode 11 72 10 [1,4,0,6,3,8,0,7,0,2] [] [] t89587 = true := by
  dsimp only [t89587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129133_ok,t129134_ok,t129135_ok,t129136_ok]
  decide +kernel
def t89586 : CertTree := (.advance 8 10 t129132)
theorem t89586_ok : checkTreeNode 11 72 10 [1,4,0,6,3,0,7,0,8,2] [] [] t89586 = true := by
  dsimp only [t89586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129132_ok]
  decide +kernel
def t89585 : CertTree := (.branch false t129128 [(2,t129129),(5,t129130),(8,t129131)])
theorem t89585_ok : checkTreeNode 11 72 10 [1,4,0,6,3,0,7,8,0,2] [] [] t89585 = true := by
  dsimp only [t89585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129128_ok,t129129_ok,t129130_ok,t129131_ok]
  decide +kernel
def t89584 : CertTree := (.branch false t129124 [(2,t129125),(7,t129126),(8,t129127)])
theorem t89584_ok : checkTreeNode 11 72 10 [1,4,0,6,3,8,7,0,0,2] [] [] t89584 = true := by
  dsimp only [t89584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129124_ok,t129125_ok,t129126_ok,t129127_ok]
  decide +kernel
def t89583 : CertTree := (.advance 4 6 t129123)
theorem t89583_ok : checkTreeNode 11 72 10 [1,4,0,6,3,7,0,8,0,2] [] [] t89583 = true := by
  dsimp only [t89583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129123_ok]
  decide +kernel
def t89582 : CertTree := (.advance 4 6 t129122)
theorem t89582_ok : checkTreeNode 11 72 10 [1,4,0,6,3,7,8,0,0,2] [] [] t89582 = true := by
  dsimp only [t89582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129122_ok]
  decide +kernel
def t53901 : CertTree := (.advance 4 6 t89600)
theorem t53901_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,0,7,8,2] [] [] t53901 = true := by
  dsimp only [t53901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89600_ok]
  decide +kernel
def t53900 : CertTree := (.advance 4 6 t89599)
theorem t53900_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,8,7,0,2] [] [] t53900 = true := by
  dsimp only [t53900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89599_ok]
  decide +kernel
def t53899 : CertTree := (.advance 4 6 t89598)
theorem t53899_ok : checkTreeNode 11 72 9 [1,4,0,8,3,6,0,7,0,2] [] [] t53899 = true := by
  dsimp only [t53899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89598_ok]
  decide +kernel
def t53898 : CertTree := (.advance 4 6 t89597)
theorem t53898_ok : checkTreeNode 11 72 9 [1,4,8,0,3,6,0,7,0,2] [] [] t53898 = true := by
  dsimp only [t53898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89597_ok]
  decide +kernel
def t53897 : CertTree := (.dual 4 [(1,p 0xa9494111ce60e728d24318818c2)] [])
theorem t53897_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,0,7,0,2] [8] [] t53897 = true := by
  decide +kernel
def t53896 : CertTree := (.advance 4 6 t89596)
theorem t53896_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,7,0,8,2] [] [] t53896 = true := by
  dsimp only [t53896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89596_ok]
  decide +kernel
def t53895 : CertTree := (.advance 4 6 t89595)
theorem t53895_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,7,8,0,2] [] [] t53895 = true := by
  dsimp only [t53895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89595_ok]
  decide +kernel
def t53894 : CertTree := (.advance 4 6 t89594)
theorem t53894_ok : checkTreeNode 11 72 9 [1,4,0,8,3,6,7,0,0,2] [] [] t53894 = true := by
  dsimp only [t53894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89594_ok]
  decide +kernel
def t53893 : CertTree := (.conflictDup 0 3 5 7)
theorem t53893_ok : checkTreeNode 11 72 9 [1,4,8,0,3,6,7,0,0,2] [] [] t53893 = true := by
  decide +kernel
def t53892 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t53892_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,7,0,0,2] [8] [] t53892 = true := by
  decide +kernel
def t53891 : CertTree := (.conflictDup 3 5 8 10)
theorem t53891_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,0,0,8,2] [] [] t53891 = true := by
  decide +kernel
def t53890 : CertTree := (.advance 4 6 t89593)
theorem t53890_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,0,8,0,2] [] [] t53890 = true := by
  dsimp only [t53890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89593_ok]
  decide +kernel
def t53889 : CertTree := (.advance 4 6 t89592)
theorem t53889_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,8,0,0,2] [] [] t53889 = true := by
  dsimp only [t53889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89592_ok]
  decide +kernel
def t53888 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t53888_ok : checkTreeNode 11 72 9 [1,4,8,7,3,6,0,0,0,2] [] [] t53888 = true := by
  decide +kernel
def t53887 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t53887_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,0,0,0,2] [8] [] t53887 = true := by
  decide +kernel
def t53886 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t53886_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,0,0,8,2] [] [] t53886 = true := by
  decide +kernel
def t53885 : CertTree := (.advance 4 6 t89591)
theorem t53885_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,0,8,0,2] [] [] t53885 = true := by
  dsimp only [t53885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89591_ok]
  decide +kernel
def t53884 : CertTree := (.advance 4 6 t89590)
theorem t53884_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,8,0,0,2] [] [] t53884 = true := by
  dsimp only [t53884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89590_ok]
  decide +kernel
def t53883 : CertTree := (.conflictDup 1 3 3 5)
theorem t53883_ok : checkTreeNode 11 72 9 [1,4,7,8,3,6,0,0,0,2] [] [] t53883 = true := by
  decide +kernel
def t53882 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t53882_ok : checkTreeNode 11 72 9 [1,4,7,0,3,6,0,0,0,2] [8] [] t53882 = true := by
  decide +kernel
def t53881 : CertTree := (.advance 3 5 t89589)
theorem t53881_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,0,7,8,2] [] [] t53881 = true := by
  dsimp only [t53881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89589_ok]
  decide +kernel
def t53880 : CertTree := (.advance 3 5 t89588)
theorem t53880_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,8,7,0,2] [] [] t53880 = true := by
  dsimp only [t53880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89588_ok]
  decide +kernel
def t53879 : CertTree := (.advance 3 5 t89587)
theorem t53879_ok : checkTreeNode 11 72 9 [1,4,0,6,3,8,0,7,0,2] [] [] t53879 = true := by
  dsimp only [t53879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89587_ok]
  decide +kernel
def t53878 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t53878_ok : checkTreeNode 11 72 9 [1,4,8,6,3,0,0,7,0,2] [] [] t53878 = true := by
  decide +kernel
def t53877 : CertTree := (.dual 5001 [(379,p 0xa94941544831439882c518828c2),(227,p 0xa9494113c631431882c418820c2),(909,p 0x29291e318c)] [])
theorem t53877_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,0,7,0,2] [8] [] t53877 = true := by
  decide +kernel
def t53876 : CertTree := (.advance 3 5 t89586)
theorem t53876_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,7,0,8,2] [] [] t53876 = true := by
  dsimp only [t53876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89586_ok]
  decide +kernel
def t53875 : CertTree := (.advance 3 5 t89585)
theorem t53875_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,7,8,0,2] [] [] t53875 = true := by
  dsimp only [t53875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89585_ok]
  decide +kernel
def t53874 : CertTree := (.advance 3 5 t89584)
theorem t53874_ok : checkTreeNode 11 72 9 [1,4,0,6,3,8,7,0,0,2] [] [] t53874 = true := by
  dsimp only [t53874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89584_ok]
  decide +kernel
def t53873 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t53873_ok : checkTreeNode 11 72 9 [1,4,8,6,3,0,7,0,0,2] [] [] t53873 = true := by
  decide +kernel
def t53872 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t53872_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,7,0,0,2] [8] [] t53872 = true := by
  decide +kernel
def t53871 : CertTree := (.conflictDup 4 6 8 10)
theorem t53871_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,0,0,8,2] [] [] t53871 = true := by
  decide +kernel
def t53870 : CertTree := (.advance 3 5 t89583)
theorem t53870_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,0,8,0,2] [] [] t53870 = true := by
  dsimp only [t53870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89583_ok]
  decide +kernel
def t53869 : CertTree := (.advance 3 5 t89582)
theorem t53869_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,8,0,0,2] [] [] t53869 = true := by
  dsimp only [t53869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89582_ok]
  decide +kernel
def t53868 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t53868_ok : checkTreeNode 11 72 9 [1,4,8,6,3,7,0,0,0,2] [] [] t53868 = true := by
  decide +kernel
def t53867 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t53867_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,0,0,0,2] [8] [] t53867 = true := by
  decide +kernel
def t27679 : CertTree := (.conflictDup 4 6 8 10)
theorem t27679_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,0,7,2] [] [] t27679 = true := by
  decide +kernel
def t27678 : CertTree := (.branch false t53897 [(2,t53898),(3,t53899),(6,t53900),(8,t53901)])
theorem t27678_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,7,0,2] [] [] t27678 = true := by
  dsimp only [t27678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53897_ok,t53898_ok,t53899_ok,t53900_ok,t53901_ok]
  decide +kernel
def t27677 : CertTree := (.branch false t53892 [(2,t53893),(3,t53894),(7,t53895),(8,t53896)])
theorem t27677_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,7,0,0,2] [] [] t27677 = true := by
  dsimp only [t27677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53892_ok,t53893_ok,t53894_ok,t53895_ok,t53896_ok]
  decide +kernel
def t27676 : CertTree := (.branch false t53887 [(2,t53888),(6,t53889),(7,t53890),(8,t53891)])
theorem t27676_ok : checkTreeNode 11 72 8 [1,4,0,7,3,6,0,0,0,2] [] [] t27676 = true := by
  dsimp only [t27676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53887_ok,t53888_ok,t53889_ok,t53890_ok,t53891_ok]
  decide +kernel
def t27675 : CertTree := (.branch false t53882 [(3,t53883),(6,t53884),(7,t53885),(8,t53886)])
theorem t27675_ok : checkTreeNode 11 72 8 [1,4,7,0,3,6,0,0,0,2] [] [] t27675 = true := by
  dsimp only [t27675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53882_ok,t53883_ok,t53884_ok,t53885_ok,t53886_ok]
  decide +kernel
def t27674 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t27674_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,0,0,2] [7] [] t27674 = true := by
  decide +kernel
def t27673 : CertTree := (.conflictDup 3 5 8 10)
theorem t27673_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,0,7,2] [] [] t27673 = true := by
  decide +kernel
def t27672 : CertTree := (.branch false t53877 [(2,t53878),(5,t53879),(6,t53880),(8,t53881)])
theorem t27672_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,7,0,2] [] [] t27672 = true := by
  dsimp only [t27672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53877_ok,t53878_ok,t53879_ok,t53880_ok,t53881_ok]
  decide +kernel
def t27671 : CertTree := (.branch false t53872 [(2,t53873),(5,t53874),(7,t53875),(8,t53876)])
theorem t27671_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,7,0,0,2] [] [] t27671 = true := by
  dsimp only [t27671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53872_ok,t53873_ok,t53874_ok,t53875_ok,t53876_ok]
  decide +kernel
def t27670 : CertTree := (.branch false t53867 [(2,t53868),(6,t53869),(7,t53870),(8,t53871)])
theorem t27670_ok : checkTreeNode 11 72 8 [1,4,0,6,3,7,0,0,0,2] [] [] t27670 = true := by
  dsimp only [t27670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53867_ok,t53868_ok,t53869_ok,t53870_ok,t53871_ok]
  decide +kernel
def t27669 : CertTree := (.dual 10 [(1,p 0x155554473143988),(1,p 0xaa279a318a),(1,p 0x2a89e318c)] [])
theorem t27669_ok : checkTreeNode 11 72 8 [1,4,7,6,3,0,0,0,0,2] [] [] t27669 = true := by
  decide +kernel
def t27668 : CertTree := (.dual 10 [(1,p 0x1555544731439882c518828c2),(1,p 0x1544f34631418c6),(1,p 0x2a89e318c)] [])
theorem t27668_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,0,0,2] [7] [] t27668 = true := by
  decide +kernel
def t11425 : CertTree := (.branch false t27674 [(2,t27675),(3,t27676),(6,t27677),(7,t27678),(8,t27679)])
theorem t11425_ok : checkTreeNode 11 72 7 [1,4,0,0,3,6,0,0,0,2] [] [] t11425 = true := by
  dsimp only [t11425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27674_ok,t27675_ok,t27676_ok,t27677_ok,t27678_ok,t27679_ok]
  decide +kernel
def t11424 : CertTree := (.branch false t27668 [(2,t27669),(5,t27670),(6,t27671),(7,t27672),(8,t27673)])
theorem t11424_ok : checkTreeNode 11 72 7 [1,4,0,6,3,0,0,0,0,2] [] [] t11424 = true := by
  dsimp only [t11424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27668_ok,t27669_ok,t27670_ok,t27671_ok,t27672_ok,t27673_ok]
  decide +kernel
end Pure11L72
