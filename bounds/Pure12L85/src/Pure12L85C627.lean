import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179605 : CertTree := (.conflictDup 5 7 7 9)
theorem t179605_ok : checkTreeNode 12 85 13 [2,1,0,11,6,4,12,9,7,8,5] [] [] t179605 = true := by
  decide +kernel
def t179604 : CertTree := (.conflictDup 1 3 9 11)
theorem t179604_ok : checkTreeNode 12 85 13 [2,1,12,11,6,4,0,9,7,8,5] [] [] t179604 = true := by
  decide +kernel
def t179603 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179603_ok : checkTreeNode 12 85 13 [2,1,0,11,6,4,0,9,7,8,5] [12] [] t179603 = true := by
  decide +kernel
def t147235 : CertTree := (.conflictDup 4 7 7 9)
theorem t147235_ok : checkTreeNode 12 85 12 [2,1,0,0,9,4,6,11,8,7,5] [] [] t147235 = true := by
  decide +kernel
def t147234 : CertTree := (.conflictDup 3 5 8 11)
theorem t147234_ok : checkTreeNode 12 85 12 [2,1,0,11,9,4,6,0,8,7,5] [] [] t147234 = true := by
  decide +kernel
def t147233 : CertTree := (.conflictDup 1 3 9 11)
theorem t147233_ok : checkTreeNode 12 85 12 [2,1,11,0,9,4,6,0,8,7,5] [] [] t147233 = true := by
  decide +kernel
def t147232 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t147232_ok : checkTreeNode 12 85 12 [2,1,0,0,9,4,6,0,8,7,5] [11] [] t147232 = true := by
  decide +kernel
def t147231 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t147231_ok : checkTreeNode 12 85 12 [2,1,0,9,0,4,6,11,8,7,5] [] [] t147231 = true := by
  decide +kernel
def t147230 : CertTree := (.conflictDup 3 5 8 11)
theorem t147230_ok : checkTreeNode 12 85 12 [2,1,0,9,11,4,6,0,8,7,5] [] [] t147230 = true := by
  decide +kernel
def t147229 : CertTree := (.conflictDup 1 3 9 11)
theorem t147229_ok : checkTreeNode 12 85 12 [2,1,11,9,0,4,6,0,8,7,5] [] [] t147229 = true := by
  decide +kernel
def t147228 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147228_ok : checkTreeNode 12 85 12 [2,1,0,9,0,4,6,0,8,7,5] [11] [] t147228 = true := by
  decide +kernel
def t147227 : CertTree := (.conflictDup 5 8 8 11)
theorem t147227_ok : checkTreeNode 12 85 12 [2,1,0,8,0,4,6,11,9,7,5] [] [] t147227 = true := by
  decide +kernel
def t147226 : CertTree := (.conflictDup 4 7 8 11)
theorem t147226_ok : checkTreeNode 12 85 12 [2,1,0,8,11,4,6,0,9,7,5] [] [] t147226 = true := by
  decide +kernel
def t147225 : CertTree := (.conflictDup 1 3 9 11)
theorem t147225_ok : checkTreeNode 12 85 12 [2,1,11,8,0,4,6,0,9,7,5] [] [] t147225 = true := by
  decide +kernel
def t147224 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147224_ok : checkTreeNode 12 85 12 [2,1,0,8,0,4,6,0,9,7,5] [11] [] t147224 = true := by
  decide +kernel
def t147223 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t147223_ok : checkTreeNode 12 85 12 [2,1,0,9,0,4,6,11,7,8,5] [] [] t147223 = true := by
  decide +kernel
def t147222 : CertTree := (.conflictDup 3 5 8 11)
theorem t147222_ok : checkTreeNode 12 85 12 [2,1,0,9,11,4,6,0,7,8,5] [] [] t147222 = true := by
  decide +kernel
def t147221 : CertTree := (.conflictDup 2 4 8 11)
theorem t147221_ok : checkTreeNode 12 85 12 [2,1,11,9,0,4,6,0,7,8,5] [] [] t147221 = true := by
  decide +kernel
def t147220 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147220_ok : checkTreeNode 12 85 12 [2,1,0,9,0,4,6,0,7,8,5] [11] [] t147220 = true := by
  decide +kernel
def t147219 : CertTree := (.conflictDup 6 8 8 11)
theorem t147219_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,11,9,8,7,5] [] [] t147219 = true := by
  decide +kernel
def t147218 : CertTree := (.conflictDup 3 5 7 9)
theorem t147218_ok : checkTreeNode 12 85 12 [2,1,0,11,6,4,0,9,8,7,5] [] [] t147218 = true := by
  decide +kernel
def t147217 : CertTree := (.conflictDup 1 3 9 11)
theorem t147217_ok : checkTreeNode 12 85 12 [2,1,11,0,6,4,0,9,8,7,5] [] [] t147217 = true := by
  decide +kernel
def t147216 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147216_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,0,9,8,7,5] [11] [] t147216 = true := by
  decide +kernel
def t147215 : CertTree := (.conflictDup 4 7 8 11)
theorem t147215_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,11,8,9,7,5] [] [] t147215 = true := by
  decide +kernel
def t147214 : CertTree := (.conflictDup 3 6 8 11)
theorem t147214_ok : checkTreeNode 12 85 12 [2,1,0,11,6,4,0,8,9,7,5] [] [] t147214 = true := by
  decide +kernel
def t147213 : CertTree := (.conflictDup 1 3 9 11)
theorem t147213_ok : checkTreeNode 12 85 12 [2,1,11,0,6,4,0,8,9,7,5] [] [] t147213 = true := by
  decide +kernel
def t147212 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147212_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,0,8,9,7,5] [11] [] t147212 = true := by
  decide +kernel
def t147211 : CertTree := (.conflictDup 6 8 8 11)
theorem t147211_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,11,9,7,8,5] [] [] t147211 = true := by
  decide +kernel
def t147210 : CertTree := (.branch false t179603 [(2,t179604),(6,t179605)])
theorem t147210_ok : checkTreeNode 12 85 12 [2,1,0,11,6,4,0,9,7,8,5] [] [] t147210 = true := by
  dsimp only [t147210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179603_ok,t179604_ok,t179605_ok]
  decide +kernel
def t147209 : CertTree := (.dual 9998 [(714,p 0x992730839468c41862083102),(1429,p 0x739c2108),(2857,p 0x39ce)] [])
theorem t147209_ok : checkTreeNode 12 85 12 [2,1,11,0,6,4,0,9,7,8,5] [] [] t147209 = true := by
  decide +kernel
def t147208 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147208_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,0,9,7,8,5] [11] [] t147208 = true := by
  decide +kernel
def t147207 : CertTree := (.conflictDup 5 8 8 11)
theorem t147207_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,11,7,9,8,5] [] [] t147207 = true := by
  decide +kernel
def t147206 : CertTree := (.conflictDup 3 5 8 10)
theorem t147206_ok : checkTreeNode 12 85 12 [2,1,0,11,6,4,0,7,9,8,5] [] [] t147206 = true := by
  decide +kernel
def t147205 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t147205_ok : checkTreeNode 12 85 12 [2,1,11,0,6,4,0,7,9,8,5] [] [] t147205 = true := by
  decide +kernel
def t147204 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147204_ok : checkTreeNode 12 85 12 [2,1,0,0,6,4,0,7,9,8,5] [11] [] t147204 = true := by
  decide +kernel
def t107539 : CertTree := (.conflictDup 3 5 8 10)
theorem t107539_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,0,6,10,7,5] [] [] t107539 = true := by
  decide +kernel
def t107538 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107538_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,10,6,0,7,5] [] [] t107538 = true := by
  decide +kernel
def t107537 : CertTree := (.conflictDup 0 3 4 6)
theorem t107537_ok : checkTreeNode 12 85 11 [2,1,10,8,9,4,0,6,0,7,5] [] [] t107537 = true := by
  decide +kernel
def t107536 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107536_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,0,6,0,7,5] [10] [] t107536 = true := by
  decide +kernel
def t107535 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t107535_ok : checkTreeNode 12 85 11 [2,1,0,0,7,4,10,6,9,8,5] [] [] t107535 = true := by
  decide +kernel
def t107534 : CertTree := (.conflictDup 3 5 8 10)
theorem t107534_ok : checkTreeNode 12 85 11 [2,1,0,10,7,4,0,6,9,8,5] [] [] t107534 = true := by
  decide +kernel
def t107533 : CertTree := (.conflictDup 0 3 9 11)
theorem t107533_ok : checkTreeNode 12 85 11 [2,1,10,0,7,4,0,6,9,8,5] [] [] t107533 = true := by
  decide +kernel
def t107532 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107532_ok : checkTreeNode 12 85 11 [2,1,0,0,7,4,0,6,9,8,5] [10] [] t107532 = true := by
  decide +kernel
def t107531 : CertTree := (.branch false t147232 [(2,t147233),(3,t147234),(7,t147235)])
theorem t107531_ok : checkTreeNode 12 85 11 [2,1,0,0,9,4,6,0,8,7,5] [] [] t107531 = true := by
  dsimp only [t107531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147232_ok,t147233_ok,t147234_ok,t147235_ok]
  decide +kernel
def t107530 : CertTree := (.branch false t147228 [(2,t147229),(4,t147230),(7,t147231)])
theorem t107530_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,6,0,8,7,5] [] [] t107530 = true := by
  dsimp only [t107530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147228_ok,t147229_ok,t147230_ok,t147231_ok]
  decide +kernel
def t107529 : CertTree := (.branch false t147224 [(2,t147225),(4,t147226),(7,t147227)])
theorem t107529_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,6,0,9,7,5] [] [] t107529 = true := by
  dsimp only [t107529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147224_ok,t147225_ok,t147226_ok,t147227_ok]
  decide +kernel
def t107528 : CertTree := (.branch false t147220 [(2,t147221),(4,t147222),(7,t147223)])
theorem t107528_ok : checkTreeNode 12 85 11 [2,1,0,9,0,4,6,0,7,8,5] [] [] t107528 = true := by
  dsimp only [t107528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147220_ok,t147221_ok,t147222_ok,t147223_ok]
  decide +kernel
def t107527 : CertTree := (.branch false t147216 [(2,t147217),(3,t147218),(6,t147219)])
theorem t107527_ok : checkTreeNode 12 85 11 [2,1,0,0,6,4,0,9,8,7,5] [] [] t107527 = true := by
  dsimp only [t107527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147216_ok,t147217_ok,t147218_ok,t147219_ok]
  decide +kernel
def t107526 : CertTree := (.branch false t147212 [(2,t147213),(3,t147214),(6,t147215)])
theorem t107526_ok : checkTreeNode 12 85 11 [2,1,0,0,6,4,0,8,9,7,5] [] [] t107526 = true := by
  dsimp only [t107526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147212_ok,t147213_ok,t147214_ok,t147215_ok]
  decide +kernel
def t107525 : CertTree := (.branch false t147208 [(2,t147209),(3,t147210),(6,t147211)])
theorem t107525_ok : checkTreeNode 12 85 11 [2,1,0,0,6,4,0,9,7,8,5] [] [] t107525 = true := by
  dsimp only [t107525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147208_ok,t147209_ok,t147210_ok,t147211_ok]
  decide +kernel
def t107524 : CertTree := (.branch false t147204 [(2,t147205),(3,t147206),(6,t147207)])
theorem t107524_ok : checkTreeNode 12 85 11 [2,1,0,0,6,4,0,7,9,8,5] [] [] t107524 = true := by
  dsimp only [t107524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147204_ok,t147205_ok,t147206_ok,t147207_ok]
  decide +kernel
def t69550 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69550_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,6,9,7,5] [] [] t69550 = true := by
  decide +kernel
def t69549 : CertTree := (.dual 10003 [(417,p 0x5cb4a05a4e2d2622414834618830c2),(833,p 0x2e525025271e314824418820c2)] [])
theorem t69549_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,9,6,0,7,5] [] [] t69549 = true := by
  decide +kernel
def t69548 : CertTree := (.branch false t107536 [(2,t107537),(6,t107538),(8,t107539)])
theorem t69548_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,0,6,0,7,5] [] [] t69548 = true := by
  dsimp only [t69548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107536_ok,t107537_ok,t107538_ok,t107539_ok]
  decide +kernel
def t69547 : CertTree := (.conflictDup 0 3 9 11)
theorem t69547_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,0,6,0,7,5] [] [] t69547 = true := by
  decide +kernel
def t69546 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69546_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,6,0,7,5] [9] [] t69546 = true := by
  decide +kernel
def t69545 : CertTree := (.branch false t107532 [(2,t107533),(3,t107534),(6,t107535)])
theorem t69545_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,6,9,8,5] [] [] t69545 = true := by
  dsimp only [t69545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107532_ok,t107533_ok,t107534_ok,t107535_ok]
  decide +kernel
def t69544 : CertTree := (.conflictDup 5 7 9 11)
theorem t69544_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,9,6,0,8,5] [] [] t69544 = true := by
  decide +kernel
def t69543 : CertTree := (.dual 12 [(1,p 0x5cb4a0a94730839441c834618830c2)] [])
theorem t69543_ok : checkTreeNode 12 85 10 [2,1,0,9,7,4,0,6,0,8,5] [] [] t69543 = true := by
  decide +kernel
def t69542 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t69542_ok : checkTreeNode 12 85 10 [2,1,9,0,7,4,0,6,0,8,5] [] [] t69542 = true := by
  decide +kernel
def t69541 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69541_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,6,0,8,5] [9] [] t69541 = true := by
  decide +kernel
def t69540 : CertTree := (.conflictDup 7 9 9 11)
theorem t69540_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,6,8,9,5] [] [] t69540 = true := by
  decide +kernel
def t69539 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t69539_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,9,6,8,0,5] [] [] t69539 = true := by
  decide +kernel
def t69538 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t69538_ok : checkTreeNode 12 85 10 [2,1,0,9,7,4,0,6,8,0,5] [] [] t69538 = true := by
  decide +kernel
def t69537 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t69537_ok : checkTreeNode 12 85 10 [2,1,9,0,7,4,0,6,8,0,5] [] [] t69537 = true := by
  decide +kernel
def t69536 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t69536_ok : checkTreeNode 12 85 10 [2,1,0,0,7,4,0,6,8,0,5] [9] [] t69536 = true := by
  decide +kernel
def t69535 : CertTree := (.conflictDup 6 8 8 10)
theorem t69535_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,6,9,8,7,5] [] [] t69535 = true := by
  decide +kernel
def t69534 : CertTree := (.advance 5 7 t107531)
theorem t69534_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,6,0,8,7,5] [] [] t69534 = true := by
  dsimp only [t69534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107531_ok]
  decide +kernel
def t69533 : CertTree := (.advance 5 7 t107530)
theorem t69533_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,6,0,8,7,5] [] [] t69533 = true := by
  dsimp only [t69533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107530_ok]
  decide +kernel
def t69532 : CertTree := (.conflictDup 0 3 9 11)
theorem t69532_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,6,0,8,7,5] [] [] t69532 = true := by
  decide +kernel
def t69531 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69531_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,6,0,8,7,5] [9] [] t69531 = true := by
  decide +kernel
def t69530 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t69530_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,6,8,9,7,5] [] [] t69530 = true := by
  decide +kernel
def t69529 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t69529_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,6,8,0,7,5] [] [] t69529 = true := by
  decide +kernel
def t69528 : CertTree := (.dual 10003 [(417,p 0x5cb4a05a4e2d2622414834618830c2),(833,p 0x2e525025271e314824418820c2)] [])
theorem t69528_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,6,8,0,7,5] [] [] t69528 = true := by
  decide +kernel
def t69527 : CertTree := (.conflictDup 0 3 9 11)
theorem t69527_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,6,8,0,7,5] [] [] t69527 = true := by
  decide +kernel
def t69526 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t69526_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,6,8,0,7,5] [9] [] t69526 = true := by
  decide +kernel
def t69525 : CertTree := (.advance 5 7 t107529)
theorem t69525_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,6,0,9,7,5] [] [] t69525 = true := by
  dsimp only [t69525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107529_ok]
  decide +kernel
def t69524 : CertTree := (.dual 10003 [(417,p 0x5cb4a05a4e2d2622414834618830c2),(833,p 0x2e525025271e314824418820c2)] [])
theorem t69524_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,6,9,0,7,5] [] [] t69524 = true := by
  decide +kernel
def t69523 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t69523_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,6,0,0,7,5] [] [] t69523 = true := by
  decide +kernel
def t69522 : CertTree := (.conflictDup 0 3 9 11)
theorem t69522_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,6,0,0,7,5] [] [] t69522 = true := by
  decide +kernel
def t69521 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69521_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,6,0,0,7,5] [9] [] t69521 = true := by
  decide +kernel
def t69520 : CertTree := (.conflictDup 6 8 8 10)
theorem t69520_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,6,9,7,8,5] [] [] t69520 = true := by
  decide +kernel
def t69519 : CertTree := (.conflictDup 4 6 9 11)
theorem t69519_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,6,0,7,8,5] [] [] t69519 = true := by
  decide +kernel
def t69518 : CertTree := (.advance 5 7 t107528)
theorem t69518_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,6,0,7,8,5] [] [] t69518 = true := by
  dsimp only [t69518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107528_ok]
  decide +kernel
def t69517 : CertTree := (.conflictDup 1 3 5 7)
theorem t69517_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,6,0,7,8,5] [] [] t69517 = true := by
  decide +kernel
def t69516 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69516_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,6,0,7,8,5] [9] [] t69516 = true := by
  decide +kernel
def t69515 : CertTree := (.advance 4 6 t107527)
theorem t69515_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,9,8,7,5] [] [] t69515 = true := by
  dsimp only [t69515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107527_ok]
  decide +kernel
def t69514 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t69514_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,9,0,8,7,5] [] [] t69514 = true := by
  decide +kernel
def t69513 : CertTree := (.conflictDup 3 5 8 10)
theorem t69513_ok : checkTreeNode 12 85 10 [2,1,0,9,6,4,0,0,8,7,5] [] [] t69513 = true := by
  decide +kernel
def t69512 : CertTree := (.conflictDup 0 3 9 11)
theorem t69512_ok : checkTreeNode 12 85 10 [2,1,9,0,6,4,0,0,8,7,5] [] [] t69512 = true := by
  decide +kernel
def t69511 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69511_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,0,8,7,5] [9] [] t69511 = true := by
  decide +kernel
def t69510 : CertTree := (.advance 4 6 t107526)
theorem t69510_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,8,9,7,5] [] [] t69510 = true := by
  dsimp only [t69510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107526_ok]
  decide +kernel
def t69509 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t69509_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,9,8,0,7,5] [] [] t69509 = true := by
  decide +kernel
def t69508 : CertTree := (.dual 12 [(1,p 0x5cb4a0a94730839441c834618830c2)] [])
theorem t69508_ok : checkTreeNode 12 85 10 [2,1,0,9,6,4,0,8,0,7,5] [] [] t69508 = true := by
  decide +kernel
def t69507 : CertTree := (.conflictDup 0 3 9 11)
theorem t69507_ok : checkTreeNode 12 85 10 [2,1,9,0,6,4,0,8,0,7,5] [] [] t69507 = true := by
  decide +kernel
def t69506 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69506_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,8,0,7,5] [9] [] t69506 = true := by
  decide +kernel
def t69505 : CertTree := (.advance 4 6 t107525)
theorem t69505_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,9,7,8,5] [] [] t69505 = true := by
  dsimp only [t69505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107525_ok]
  decide +kernel
def t69504 : CertTree := (.conflictDup 5 7 9 11)
theorem t69504_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,9,0,7,8,5] [] [] t69504 = true := by
  decide +kernel
def t69503 : CertTree := (.conflictDup 3 5 8 10)
theorem t69503_ok : checkTreeNode 12 85 10 [2,1,0,9,6,4,0,0,7,8,5] [] [] t69503 = true := by
  decide +kernel
def t69502 : CertTree := (.conflictDup 1 3 4 6)
theorem t69502_ok : checkTreeNode 12 85 10 [2,1,9,0,6,4,0,0,7,8,5] [] [] t69502 = true := by
  decide +kernel
def t69501 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69501_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,0,7,8,5] [9] [] t69501 = true := by
  decide +kernel
def t69500 : CertTree := (.advance 4 6 t107524)
theorem t69500_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,7,9,8,5] [] [] t69500 = true := by
  dsimp only [t69500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107524_ok]
  decide +kernel
def t69499 : CertTree := (.conflictDup 5 7 9 11)
theorem t69499_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,9,7,0,8,5] [] [] t69499 = true := by
  decide +kernel
def t69498 : CertTree := (.dual 12 [(1,p 0x5cb4a0a94730839441c834618830c2)] [])
theorem t69498_ok : checkTreeNode 12 85 10 [2,1,0,9,6,4,0,7,0,8,5] [] [] t69498 = true := by
  decide +kernel
def t69497 : CertTree := (.conflictDup 1 3 4 6)
theorem t69497_ok : checkTreeNode 12 85 10 [2,1,9,0,6,4,0,7,0,8,5] [] [] t69497 = true := by
  decide +kernel
def t69496 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69496_ok : checkTreeNode 12 85 10 [2,1,0,0,6,4,0,7,0,8,5] [9] [] t69496 = true := by
  decide +kernel
def t37251 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37251_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,6,8,7,5] [] [] t37251 = true := by
  decide +kernel
def t37250 : CertTree := (.conflictDup 5 7 9 11)
theorem t37250_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,8,6,0,7,5] [] [] t37250 = true := by
  decide +kernel
def t37249 : CertTree := (.conflictDup 4 6 9 11)
theorem t37249_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,0,6,0,7,5] [] [] t37249 = true := by
  decide +kernel
def t37248 : CertTree := (.branch false t69546 [(2,t69547),(4,t69548),(6,t69549),(8,t69550)])
theorem t37248_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,0,6,0,7,5] [] [] t37248 = true := by
  dsimp only [t37248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69546_ok,t69547_ok,t69548_ok,t69549_ok,t69550_ok]
  decide +kernel
def t37247 : CertTree := (.dual 10002 [(476,p 0xb96941120e61e68841842082102),(953,p 0xb94941120e61e68841842082102),(476,p 0xa92941120e61a2108),(952,p 0x4a521ce71a2108)] [])
theorem t37247_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,0,6,0,7,5] [] [] t37247 = true := by
  decide +kernel
def t37246 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37246_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,6,0,7,5] [8] [] t37246 = true := by
  decide +kernel
def t37245 : CertTree := (.branch false t69541 [(2,t69542),(3,t69543),(6,t69544),(8,t69545)])
theorem t37245_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,0,6,0,8,5] [] [] t37245 = true := by
  dsimp only [t37245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69541_ok,t69542_ok,t69543_ok,t69544_ok,t69545_ok]
  decide +kernel
def t37244 : CertTree := (.branch false t69536 [(2,t69537),(3,t69538),(6,t69539),(9,t69540)])
theorem t37244_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,0,6,8,0,5] [] [] t37244 = true := by
  dsimp only [t37244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69536_ok,t69537_ok,t69538_ok,t69539_ok,t69540_ok]
  decide +kernel
def t37243 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t37243_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,8,6,0,0,5] [] [] t37243 = true := by
  decide +kernel
def t37242 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t37242_ok : checkTreeNode 12 85 9 [2,1,0,8,7,4,0,6,0,0,5] [] [] t37242 = true := by
  decide +kernel
def t37241 : CertTree := (.conflictDup 0 3 4 6)
theorem t37241_ok : checkTreeNode 12 85 9 [2,1,8,0,7,4,0,6,0,0,5] [] [] t37241 = true := by
  decide +kernel
def t37240 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t37240_ok : checkTreeNode 12 85 9 [2,1,0,0,7,4,0,6,0,0,5] [8] [] t37240 = true := by
  decide +kernel
def t37239 : CertTree := (.branch false t69531 [(2,t69532),(3,t69533),(4,t69534),(7,t69535)])
theorem t37239_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,6,0,8,7,5] [] [] t37239 = true := by
  dsimp only [t37239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69531_ok,t69532_ok,t69533_ok,t69534_ok,t69535_ok]
  decide +kernel
def t37238 : CertTree := (.branch false t69526 [(2,t69527),(3,t69528),(4,t69529),(8,t69530)])
theorem t37238_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,6,8,0,7,5] [] [] t37238 = true := by
  dsimp only [t37238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69526_ok,t69527_ok,t69528_ok,t69529_ok,t69530_ok]
  decide +kernel
def t37237 : CertTree := (.conflictDup 4 6 9 11)
theorem t37237_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,6,0,0,7,5] [] [] t37237 = true := by
  decide +kernel
def t37236 : CertTree := (.branch false t69521 [(2,t69522),(4,t69523),(7,t69524),(8,t69525)])
theorem t37236_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,6,0,0,7,5] [] [] t37236 = true := by
  dsimp only [t37236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69521_ok,t69522_ok,t69523_ok,t69524_ok,t69525_ok]
  decide +kernel
def t37235 : CertTree := (.dual 10001 [(1667,p 0xaa6420e2106162108),(3333,p 0x132108162108),(1667,p 0x2529162108),(3333,p 0x162108)] [])
theorem t37235_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,6,0,0,7,5] [] [] t37235 = true := by
  decide +kernel
def t37234 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t37234_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,6,0,0,7,5] [8] [] t37234 = true := by
  decide +kernel
def t37233 : CertTree := (.branch false t69516 [(2,t69517),(3,t69518),(4,t69519),(7,t69520)])
theorem t37233_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,6,0,7,8,5] [] [] t37233 = true := by
  dsimp only [t37233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69516_ok,t69517_ok,t69518_ok,t69519_ok,t69520_ok]
  decide +kernel
def t37232 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t37232_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,6,8,7,0,5] [] [] t37232 = true := by
  decide +kernel
def t37231 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37231_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,6,0,7,0,5] [] [] t37231 = true := by
  decide +kernel
def t37230 : CertTree := (.dual 10002 [(1667,p 0x172d49264a0e25061e394824418820c2),(3333,p 0x5294)] [])
theorem t37230_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,6,0,7,0,5] [] [] t37230 = true := by
  decide +kernel
def t37229 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t37229_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,6,0,7,0,5] [] [] t37229 = true := by
  decide +kernel
def t37228 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t37228_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,6,0,7,0,5] [8] [] t37228 = true := by
  decide +kernel
def t37227 : CertTree := (.branch false t69511 [(2,t69512),(3,t69513),(6,t69514),(7,t69515)])
theorem t37227_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,0,8,7,5] [] [] t37227 = true := by
  dsimp only [t37227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69511_ok,t69512_ok,t69513_ok,t69514_ok,t69515_ok]
  decide +kernel
def t37226 : CertTree := (.branch false t69506 [(2,t69507),(3,t69508),(6,t69509),(8,t69510)])
theorem t37226_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,8,0,7,5] [] [] t37226 = true := by
  dsimp only [t37226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69506_ok,t69507_ok,t69508_ok,t69509_ok,t69510_ok]
  decide +kernel
def t37225 : CertTree := (.conflictDup 5 7 9 11)
theorem t37225_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,8,0,0,7,5] [] [] t37225 = true := by
  decide +kernel
def t37224 : CertTree := (.dual 9997 [(500,p 0xbaeb94730939441c834618830c2),(333,p 0xbae992730839439c834618830c2)] [])
theorem t37224_ok : checkTreeNode 12 85 9 [2,1,0,8,6,4,0,0,0,7,5] [] [] t37224 = true := by
  decide +kernel
def t37223 : CertTree := (.dual 10000 [(526,p 0xbaa890730739468c41862083102),(3685,p 0x5513c73982108)] [])
theorem t37223_ok : checkTreeNode 12 85 9 [2,1,8,0,6,4,0,0,0,7,5] [] [] t37223 = true := by
  decide +kernel
def t37222 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t37222_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,0,0,7,5] [8] [] t37222 = true := by
  decide +kernel
def t37221 : CertTree := (.branch false t69501 [(2,t69502),(3,t69503),(6,t69504),(7,t69505)])
theorem t37221_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,0,7,8,5] [] [] t37221 = true := by
  dsimp only [t37221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69501_ok,t69502_ok,t69503_ok,t69504_ok,t69505_ok]
  decide +kernel
def t37220 : CertTree := (.dual 10003 [(741,p 0x172d4916a41728e612728f34618830c2),(370,p 0x1729490e73891c318818c2)] [])
theorem t37220_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,8,7,0,5] [] [] t37220 = true := by
  decide +kernel
def t37219 : CertTree := (.dual 10003 [(667,p 0x172d492e5a0e250612828f34618830c2),(666,p 0x5cb524990838b1c318818c2)] [])
theorem t37219_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,8,0,7,0,5] [] [] t37219 = true := by
  decide +kernel
def t37218 : CertTree := (.dual 10005 [(312,p 0x172d492eb92730839439c834618830c2),(313,p 0x172d492eb92730839439c834518828c2),(313,p 0x172d492ea92730839439c834518828c2)] [])
theorem t37218_ok : checkTreeNode 12 85 9 [2,1,0,8,6,4,0,0,7,0,5] [] [] t37218 = true := by
  decide +kernel
def t37217 : CertTree := (.dual 9998 [(294,p 0x172d492eb94730a39488e41862083102),(294,p 0x172d492ea92730939478c41862083102),(294,p 0x172d492688e73073943108),(294,p 0x172d492678e73073943108),(883,p 0xb5284210),(882,p 0x5294)] [])
theorem t37217_ok : checkTreeNode 12 85 9 [2,1,8,0,6,4,0,0,7,0,5] [] [] t37217 = true := by
  decide +kernel
def t37216 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t37216_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,0,7,0,5] [8] [] t37216 = true := by
  decide +kernel
def t37215 : CertTree := (.branch false t69496 [(2,t69497),(3,t69498),(6,t69499),(8,t69500)])
theorem t37215_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,7,0,8,5] [] [] t37215 = true := by
  dsimp only [t37215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69496_ok,t69497_ok,t69498_ok,t69499_ok,t69500_ok]
  decide +kernel
def t37214 : CertTree := (.dual 10003 [(741,p 0x172d4916a41728e612728f34618830c2),(370,p 0x1729490e73891c318818c2)] [])
theorem t37214_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,7,8,0,5] [] [] t37214 = true := by
  decide +kernel
def t37213 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t37213_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,8,7,0,0,5] [] [] t37213 = true := by
  decide +kernel
def t37212 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t37212_ok : checkTreeNode 12 85 9 [2,1,0,8,6,4,0,7,0,0,5] [] [] t37212 = true := by
  decide +kernel
def t37211 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t37211_ok : checkTreeNode 12 85 9 [2,1,8,0,6,4,0,7,0,0,5] [] [] t37211 = true := by
  decide +kernel
def t37210 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t37210_ok : checkTreeNode 12 85 9 [2,1,0,0,6,4,0,7,0,0,5] [8] [] t37210 = true := by
  decide +kernel
def t18748 : CertTree := (.branch false t37246 [(2,t37247),(3,t37248),(4,t37249),(6,t37250),(8,t37251)])
theorem t18748_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,6,0,7,5] [] [] t18748 = true := by
  dsimp only [t18748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37246_ok,t37247_ok,t37248_ok,t37249_ok,t37250_ok,t37251_ok]
  decide +kernel
def t18747 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3cd24418820c2)] [])
theorem t18747_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,6,7,0,5] [] [] t18747 = true := by
  decide +kernel
def t18746 : CertTree := (.dual 9996 [(370,p 0x2eb96940b49c5a4c4d134618830c2),(741,p 0x175ca4a04a4e3cd24418820c2),(370,p 0xba64a503491c318818c2)] [])
theorem t18746_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,7,6,0,0,5] [] [] t18746 = true := by
  decide +kernel
def t18745 : CertTree := (.branch false t37240 [(2,t37241),(3,t37242),(6,t37243),(8,t37244),(9,t37245)])
theorem t18745_ok : checkTreeNode 12 85 8 [2,1,0,0,7,4,0,6,0,0,5] [] [] t18745 = true := by
  dsimp only [t18745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37240_ok,t37241_ok,t37242_ok,t37243_ok,t37244_ok,t37245_ok]
  decide +kernel
def t18744 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t18744_ok : checkTreeNode 12 85 8 [2,1,0,7,0,4,0,6,0,0,5] [] [] t18744 = true := by
  decide +kernel
def t18743 : CertTree := (.dual 20 [(1,p 0x2eb96941324e62268841842082102),(2,p 0x2eb94941120e61e68841842082102),(2,p 0x2e4a521ce71a2108)] [])
theorem t18743_ok : checkTreeNode 12 85 8 [2,1,7,0,0,4,0,6,0,0,5] [] [] t18743 = true := by
  decide +kernel
def t18742 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t18742_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,6,0,0,5] [7] [] t18742 = true := by
  decide +kernel
def t18741 : CertTree := (.branch false t37234 [(2,t37235),(3,t37236),(4,t37237),(7,t37238),(8,t37239)])
theorem t18741_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,6,0,0,7,5] [] [] t18741 = true := by
  dsimp only [t18741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37234_ok,t37235_ok,t37236_ok,t37237_ok,t37238_ok,t37239_ok]
  decide +kernel
def t18740 : CertTree := (.branch false t37228 [(2,t37229),(3,t37230),(4,t37231),(7,t37232),(9,t37233)])
theorem t18740_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,6,0,7,0,5] [] [] t18740 = true := by
  dsimp only [t18740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37228_ok,t37229_ok,t37230_ok,t37231_ok,t37232_ok,t37233_ok]
  decide +kernel
def t18739 : CertTree := (.dual 10005 [(385,p 0x2eb96940b49c5a4c4d13c718830c2),(384,p 0x2eb94940949c4a4c44b24418820c2),(385,p 0x175ca4a04a4e3cb24418820c2)] [])
theorem t18739_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,6,7,0,0,5] [] [] t18739 = true := by
  decide +kernel
def t18738 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t18738_ok : checkTreeNode 12 85 8 [2,1,0,0,7,4,6,0,0,0,5] [] [] t18738 = true := by
  decide +kernel
def t18737 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t18737_ok : checkTreeNode 12 85 8 [2,1,0,7,0,4,6,0,0,0,5] [] [] t18737 = true := by
  decide +kernel
def t18736 : CertTree := (.conflictDup 0 3 5 7)
theorem t18736_ok : checkTreeNode 12 85 8 [2,1,7,0,0,4,6,0,0,0,5] [] [] t18736 = true := by
  decide +kernel
def t18735 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t18735_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,6,0,0,0,5] [7] [] t18735 = true := by
  decide +kernel
def t18734 : CertTree := (.branch false t37222 [(2,t37223),(3,t37224),(6,t37225),(7,t37226),(8,t37227)])
theorem t18734_ok : checkTreeNode 12 85 8 [2,1,0,0,6,4,0,0,0,7,5] [] [] t18734 = true := by
  dsimp only [t18734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37222_ok,t37223_ok,t37224_ok,t37225_ok,t37226_ok,t37227_ok]
  decide +kernel
def t18733 : CertTree := (.branch false t37216 [(2,t37217),(3,t37218),(6,t37219),(7,t37220),(9,t37221)])
theorem t18733_ok : checkTreeNode 12 85 8 [2,1,0,0,6,4,0,0,7,0,5] [] [] t18733 = true := by
  dsimp only [t18733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37216_ok,t37217_ok,t37218_ok,t37219_ok,t37220_ok,t37221_ok]
  decide +kernel
def t18732 : CertTree := (.branch false t37210 [(2,t37211),(3,t37212),(6,t37213),(8,t37214),(9,t37215)])
theorem t18732_ok : checkTreeNode 12 85 8 [2,1,0,0,6,4,0,7,0,0,5] [] [] t18732 = true := by
  dsimp only [t18732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37210_ok,t37211_ok,t37212_ok,t37213_ok,t37214_ok,t37215_ok]
  decide +kernel
def t18731 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t18731_ok : checkTreeNode 12 85 8 [2,1,0,0,6,4,7,0,0,0,5] [] [] t18731 = true := by
  decide +kernel
def t18730 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t18730_ok : checkTreeNode 12 85 8 [2,1,0,7,6,4,0,0,0,0,5] [] [] t18730 = true := by
  decide +kernel
def t18729 : CertTree := (.conflictDup 0 3 4 6)
theorem t18729_ok : checkTreeNode 12 85 8 [2,1,7,0,6,4,0,0,0,0,5] [] [] t18729 = true := by
  decide +kernel
def t18728 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t18728_ok : checkTreeNode 12 85 8 [2,1,0,0,6,4,0,0,0,0,5] [7] [] t18728 = true := by
  decide +kernel
def t8721 : CertTree := (.branch false t18742 [(2,t18743),(3,t18744),(4,t18745),(6,t18746),(8,t18747),(9,t18748)])
theorem t8721_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,6,0,0,5] [] [] t8721 = true := by
  dsimp only [t8721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18742_ok,t18743_ok,t18744_ok,t18745_ok,t18746_ok,t18747_ok,t18748_ok]
  decide +kernel
def t8720 : CertTree := (.branch false t18735 [(2,t18736),(3,t18737),(4,t18738),(7,t18739),(8,t18740),(9,t18741)])
theorem t8720_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,6,0,0,0,5] [] [] t8720 = true := by
  dsimp only [t8720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18735_ok,t18736_ok,t18737_ok,t18738_ok,t18739_ok,t18740_ok,t18741_ok]
  decide +kernel
def t8719 : CertTree := (.branch false t18728 [(2,t18729),(3,t18730),(6,t18731),(7,t18732),(8,t18733),(9,t18734)])
theorem t8719_ok : checkTreeNode 12 85 7 [2,1,0,0,6,4,0,0,0,0,5] [] [] t8719 = true := by
  dsimp only [t8719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18728_ok,t18729_ok,t18730_ok,t18731_ok,t18732_ok,t18733_ok,t18734_ok]
  decide +kernel
end Pure12L85
