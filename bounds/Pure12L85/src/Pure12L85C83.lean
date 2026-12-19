import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203306 : CertTree := (.conflictDup 6 8 8 11)
theorem t203306_ok : checkTreeNode 12 85 15 [1,8,12,3,0,6,4,14,11,2,5] [] [] t203306 = true := by
  decide +kernel
def t203305 : CertTree := (.conflictDup 0 4 4 7)
theorem t203305_ok : checkTreeNode 12 85 15 [1,8,12,3,14,6,4,0,11,2,5] [] [] t203305 = true := by
  decide +kernel
def t203304 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203304_ok : checkTreeNode 12 85 15 [1,8,12,3,0,6,4,0,11,2,5] [14] [] t203304 = true := by
  decide +kernel
def t203303 : CertTree := (.conflictDup 1 3 6 8)
theorem t203303_ok : checkTreeNode 12 85 15 [1,8,12,3,0,4,6,14,11,2,5] [] [] t203303 = true := by
  decide +kernel
def t203302 : CertTree := (.conflictDup 4 6 8 11)
theorem t203302_ok : checkTreeNode 12 85 15 [1,8,12,3,14,4,6,0,11,2,5] [] [] t203302 = true := by
  decide +kernel
def t203301 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203301_ok : checkTreeNode 12 85 15 [1,8,12,3,0,4,6,0,11,2,5] [14] [] t203301 = true := by
  decide +kernel
def t190540 : CertTree := (.branch false t203304 [(4,t203305),(7,t203306)])
theorem t190540_ok : checkTreeNode 12 85 14 [1,8,12,3,0,6,4,0,11,2,5] [] [] t190540 = true := by
  dsimp only [t190540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203304_ok,t203305_ok,t203306_ok]
  decide +kernel
def t190539 : CertTree := (.branch false t203301 [(4,t203302),(7,t203303)])
theorem t190539_ok : checkTreeNode 12 85 14 [1,8,12,3,0,4,6,0,11,2,5] [] [] t190539 = true := by
  dsimp only [t190539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203301_ok,t203302_ok,t203303_ok]
  decide +kernel
def t165231 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165231_ok : checkTreeNode 12 85 13 [1,8,0,3,0,6,4,12,11,2,5] [] [] t165231 = true := by
  decide +kernel
def t165230 : CertTree := (.conflictDup 4 6 8 11)
theorem t165230_ok : checkTreeNode 12 85 13 [1,8,0,3,12,6,4,0,11,2,5] [] [] t165230 = true := by
  decide +kernel
def t165229 : CertTree := (.advance 8 10 t190540)
theorem t165229_ok : checkTreeNode 12 85 13 [1,8,12,3,0,6,4,0,11,2,5] [] [] t165229 = true := by
  dsimp only [t165229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190540_ok]
  decide +kernel
def t165228 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165228_ok : checkTreeNode 12 85 13 [1,8,0,3,0,6,4,0,11,2,5] [12] [] t165228 = true := by
  decide +kernel
def t165227 : CertTree := (.conflictDup 1 3 8 11)
theorem t165227_ok : checkTreeNode 12 85 13 [1,8,11,3,0,6,4,0,12,2,5] [] [] t165227 = true := by
  decide +kernel
def t165226 : CertTree := (.conflictDup 1 4 5 8)
theorem t165226_ok : checkTreeNode 12 85 13 [1,8,11,3,0,6,4,12,0,2,5] [] [] t165226 = true := by
  decide +kernel
def t165225 : CertTree := (.conflictDup 1 4 4 7)
theorem t165225_ok : checkTreeNode 12 85 13 [1,8,11,3,12,6,4,0,0,2,5] [] [] t165225 = true := by
  decide +kernel
def t165224 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165224_ok : checkTreeNode 12 85 13 [1,8,11,3,0,6,4,0,0,2,5] [12] [] t165224 = true := by
  decide +kernel
def t165223 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t165223_ok : checkTreeNode 12 85 13 [1,9,0,3,0,4,11,12,6,2,5] [] [] t165223 = true := by
  decide +kernel
def t165222 : CertTree := (.conflictDup 3 5 5 7)
theorem t165222_ok : checkTreeNode 12 85 13 [1,9,0,3,12,4,11,0,6,2,5] [] [] t165222 = true := by
  decide +kernel
def t165221 : CertTree := (.conflictDup 2 4 5 7)
theorem t165221_ok : checkTreeNode 12 85 13 [1,9,12,3,0,4,11,0,6,2,5] [] [] t165221 = true := by
  decide +kernel
def t165220 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165220_ok : checkTreeNode 12 85 13 [1,9,0,3,0,4,11,0,6,2,5] [12] [] t165220 = true := by
  decide +kernel
def t165219 : CertTree := (.conflictDup 6 8 8 11)
theorem t165219_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,12,11,2,5] [] [] t165219 = true := by
  decide +kernel
def t165218 : CertTree := (.dual 10004 [(667,p 0x172d0716830841442083c618830c2),(666,p 0x842020c6)] [])
theorem t165218_ok : checkTreeNode 12 85 13 [1,8,0,3,12,4,6,0,11,2,5] [] [] t165218 = true := by
  decide +kernel
def t165217 : CertTree := (.advance 8 10 t190539)
theorem t165217_ok : checkTreeNode 12 85 13 [1,8,12,3,0,4,6,0,11,2,5] [] [] t165217 = true := by
  dsimp only [t165217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190539_ok]
  decide +kernel
def t165216 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165216_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,0,11,2,5] [12] [] t165216 = true := by
  decide +kernel
def t165215 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165215_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,11,12,2,5] [] [] t165215 = true := by
  decide +kernel
def t165214 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t165214_ok : checkTreeNode 12 85 13 [1,8,0,3,12,4,6,11,0,2,5] [] [] t165214 = true := by
  decide +kernel
def t165213 : CertTree := (.conflictDup 0 3 5 8)
theorem t165213_ok : checkTreeNode 12 85 13 [1,8,12,3,0,4,6,11,0,2,5] [] [] t165213 = true := by
  decide +kernel
def t165212 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165212_ok : checkTreeNode 12 85 13 [1,8,0,3,0,4,6,11,0,2,5] [12] [] t165212 = true := by
  decide +kernel
def t165211 : CertTree := (.conflictDup 1 3 8 11)
theorem t165211_ok : checkTreeNode 12 85 13 [1,8,11,3,0,4,6,0,12,2,5] [] [] t165211 = true := by
  decide +kernel
def t165210 : CertTree := (.conflictDup 1 4 5 8)
theorem t165210_ok : checkTreeNode 12 85 13 [1,8,11,3,0,4,6,12,0,2,5] [] [] t165210 = true := by
  decide +kernel
def t165209 : CertTree := (.conflictDup 1 4 4 7)
theorem t165209_ok : checkTreeNode 12 85 13 [1,8,11,3,12,4,6,0,0,2,5] [] [] t165209 = true := by
  decide +kernel
def t165208 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165208_ok : checkTreeNode 12 85 13 [1,8,11,3,0,4,6,0,0,2,5] [12] [] t165208 = true := by
  decide +kernel
def t128483 : CertTree := (.branch false t165228 [(2,t165229),(4,t165230),(7,t165231)])
theorem t128483_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,4,0,11,2,5] [] [] t128483 = true := by
  dsimp only [t128483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165228_ok,t165229_ok,t165230_ok,t165231_ok]
  decide +kernel
def t128482 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d262241483c518828c2),(1,p 0x2e5a5029271e39482c418820c2)] [])
theorem t128482_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,4,11,0,2,5] [] [] t128482 = true := by
  decide +kernel
def t128481 : CertTree := (.dual 9997 [(141,p 0x5d72d0716830941442083c718838c2),(422,p 0x5d72d0716830841442083c718838c2),(141,p 0x5d72d0716830841442083c518828c2)] [])
theorem t128481_ok : checkTreeNode 12 85 12 [1,8,0,3,11,6,4,0,0,2,5] [] [] t128481 = true := by
  decide +kernel
def t128480 : CertTree := (.branch false t165224 [(4,t165225),(7,t165226),(8,t165227)])
theorem t128480_ok : checkTreeNode 12 85 12 [1,8,11,3,0,6,4,0,0,2,5] [] [] t128480 = true := by
  dsimp only [t128480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165224_ok,t165225_ok,t165226_ok,t165227_ok]
  decide +kernel
def t128479 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128479_ok : checkTreeNode 12 85 12 [1,8,0,3,0,6,4,0,0,2,5] [11] [] t128479 = true := by
  decide +kernel
def t128478 : CertTree := (.dual 4 [(1,p 0x111ce61a314824318818c2)] [])
theorem t128478_ok : checkTreeNode 12 85 12 [1,9,0,3,0,4,0,11,6,2,5] [] [] t128478 = true := by
  decide +kernel
def t128477 : CertTree := (.branch false t165220 [(2,t165221),(4,t165222),(7,t165223)])
theorem t128477_ok : checkTreeNode 12 85 12 [1,9,0,3,0,4,11,0,6,2,5] [] [] t128477 = true := by
  dsimp only [t128477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165220_ok,t165221_ok,t165222_ok,t165223_ok]
  decide +kernel
def t128476 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x113c739818c6),(1,p 0x2239ce)] [])
theorem t128476_ok : checkTreeNode 12 85 12 [1,9,0,3,11,4,0,0,6,2,5] [] [] t128476 = true := by
  decide +kernel
def t128475 : CertTree := (.dual 9 [(1,p 0x5d120e61e3148),(1,p 0x54f1ce61a3148),(2,p 0x39ce)] [])
theorem t128475_ok : checkTreeNode 12 85 12 [1,9,11,3,0,4,0,0,6,2,5] [] [] t128475 = true := by
  decide +kernel
def t128474 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t128474_ok : checkTreeNode 12 85 12 [1,9,0,3,0,4,0,0,6,2,5] [11] [] t128474 = true := by
  decide +kernel
def t128473 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t128473_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,10,6,11,2,5] [] [] t128473 = true := by
  decide +kernel
def t128472 : CertTree := (.conflictDup 3 5 5 7)
theorem t128472_ok : checkTreeNode 12 85 12 [1,8,0,3,11,4,10,6,0,2,5] [] [] t128472 = true := by
  decide +kernel
def t128471 : CertTree := (.conflictDup 0 3 5 8)
theorem t128471_ok : checkTreeNode 12 85 12 [1,8,11,3,0,4,10,6,0,2,5] [] [] t128471 = true := by
  decide +kernel
def t128470 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128470_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,10,6,0,2,5] [11] [] t128470 = true := by
  decide +kernel
def t128469 : CertTree := (.branch false t165216 [(2,t165217),(4,t165218),(7,t165219)])
theorem t128469_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,6,0,11,2,5] [] [] t128469 = true := by
  dsimp only [t128469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165216_ok,t165217_ok,t165218_ok,t165219_ok]
  decide +kernel
def t128468 : CertTree := (.branch false t165212 [(2,t165213),(4,t165214),(8,t165215)])
theorem t128468_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,6,11,0,2,5] [] [] t128468 = true := by
  dsimp only [t128468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165212_ok,t165213_ok,t165214_ok,t165215_ok]
  decide +kernel
def t128467 : CertTree := (.dual 9997 [(141,p 0x5d72d0716830941442083c718838c2),(422,p 0x5d72d0716830841442083c718838c2),(141,p 0x5d72d0716830841442083c518828c2)] [])
theorem t128467_ok : checkTreeNode 12 85 12 [1,8,0,3,11,4,6,0,0,2,5] [] [] t128467 = true := by
  decide +kernel
def t128466 : CertTree := (.branch false t165208 [(4,t165209),(7,t165210),(8,t165211)])
theorem t128466_ok : checkTreeNode 12 85 12 [1,8,11,3,0,4,6,0,0,2,5] [] [] t128466 = true := by
  dsimp only [t128466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165208_ok,t165209_ok,t165210_ok,t165211_ok]
  decide +kernel
def t128465 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128465_ok : checkTreeNode 12 85 12 [1,8,0,3,0,4,6,0,0,2,5] [11] [] t128465 = true := by
  decide +kernel
def t91174 : CertTree := (.branch false t128479 [(2,t128480),(4,t128481),(7,t128482),(8,t128483)])
theorem t91174_ok : checkTreeNode 12 85 11 [1,8,0,3,0,6,4,0,0,2,5] [] [] t91174 = true := by
  dsimp only [t91174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128479_ok,t128480_ok,t128481_ok,t128482_ok,t128483_ok]
  decide +kernel
def t91173 : CertTree := (.branch false t128474 [(2,t128475),(4,t128476),(6,t128477),(7,t128478)])
theorem t91173_ok : checkTreeNode 12 85 11 [1,9,0,3,0,4,0,0,6,2,5] [] [] t91173 = true := by
  dsimp only [t91173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128474_ok,t128475_ok,t128476_ok,t128477_ok,t128478_ok]
  decide +kernel
def t91172 : CertTree := (.dual 10002 [(1429,p 0x1120e61e314824418820c2),(714,p 0x2241cc34629020c6)] [])
theorem t91172_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,0,6,10,2,5] [] [] t91172 = true := by
  decide +kernel
def t91171 : CertTree := (.branch false t128470 [(2,t128471),(4,t128472),(8,t128473)])
theorem t91171_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,10,6,0,2,5] [] [] t91171 = true := by
  dsimp only [t91171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128470_ok,t128471_ok,t128472_ok,t128473_ok]
  decide +kernel
def t91170 : CertTree := (.dual 10002 [(532,p 0x5cb4a0b94730839441c834618830c2),(425,p 0x2e5a5044839839ca2c418820c2),(320,p 0x2e525044739820c6)] [])
theorem t91170_ok : checkTreeNode 12 85 11 [1,8,0,3,10,4,0,6,0,2,5] [] [] t91170 = true := by
  decide +kernel
def t91169 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t91169_ok : checkTreeNode 12 85 11 [1,8,10,3,0,4,0,6,0,2,5] [] [] t91169 = true := by
  decide +kernel
def t91168 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91168_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,0,6,0,2,5] [10] [] t91168 = true := by
  decide +kernel
def t91167 : CertTree := (.branch false t128465 [(2,t128466),(4,t128467),(7,t128468),(8,t128469)])
theorem t91167_ok : checkTreeNode 12 85 11 [1,8,0,3,0,4,6,0,0,2,5] [] [] t91167 = true := by
  dsimp only [t91167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128465_ok,t128466_ok,t128467_ok,t128468_ok,t128469_ok]
  decide +kernel
def t54844 : CertTree := (.advance 5 7 t91174)
theorem t54844_ok : checkTreeNode 12 85 10 [1,8,0,3,0,6,4,0,0,2,5] [] [] t54844 = true := by
  dsimp only [t54844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91174_ok]
  decide +kernel
def t54843 : CertTree := (.dual 10002 [(159,p 0x2e51cc4472906922082),(1111,p 0x2641cc3c62905922082),(476,p 0x2239cc34629048a1082)] [])
theorem t54843_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,0,9,6,2,5] [] [] t54843 = true := by
  decide +kernel
def t54842 : CertTree := (.conflictDup 5 7 8 11)
theorem t54842_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,9,0,6,2,5] [] [] t54842 = true := by
  decide +kernel
def t54841 : CertTree := (.conflictDup 4 6 8 11)
theorem t54841_ok : checkTreeNode 12 85 10 [1,0,0,3,9,4,0,0,6,2,5] [] [] t54841 = true := by
  decide +kernel
def t54840 : CertTree := (.dual 10002 [(294,p 0x5d320e61e394818a3122082),(882,p 0x5d320e61e314814a3122082),(295,p 0x5511ce61e314814a3122082),(588,p 0x2239ce14a50a1082)] [])
theorem t54840_ok : checkTreeNode 12 85 10 [1,0,9,3,0,4,0,0,6,2,5] [] [] t54840 = true := by
  decide +kernel
def t54839 : CertTree := (.advance 0 2 t91173)
theorem t54839_ok : checkTreeNode 12 85 10 [1,9,0,3,0,4,0,0,6,2,5] [] [] t54839 = true := by
  dsimp only [t54839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91173_ok]
  decide +kernel
def t54838 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t54838_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,0,0,6,2,5] [9] [] t54838 = true := by
  decide +kernel
def t54837 : CertTree := (.branch false t91168 [(2,t91169),(4,t91170),(6,t91171),(8,t91172)])
theorem t54837_ok : checkTreeNode 12 85 10 [1,8,0,3,0,4,0,6,0,2,5] [] [] t54837 = true := by
  dsimp only [t54837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91168_ok,t91169_ok,t91170_ok,t91171_ok,t91172_ok]
  decide +kernel
def t54836 : CertTree := (.advance 5 7 t91167)
theorem t54836_ok : checkTreeNode 12 85 10 [1,8,0,3,0,4,6,0,0,2,5] [] [] t54836 = true := by
  dsimp only [t54836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91167_ok]
  decide +kernel
def t29259 : CertTree := (.conflictDup 5 7 8 10)
theorem t29259_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,0,8,2,5] [] [] t29259 = true := by
  decide +kernel
def t29258 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c44829079a3082),(416,p 0xb96940b49c5a4c4482905922082),(1667,p 0x38a1082)] [])
theorem t29258_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,8,0,2,5] [] [] t29258 = true := by
  decide +kernel
def t29257 : CertTree := (.dual 9999 [(588,p 0xbae5a0e290610828841079e3882),(1177,p 0x1744841c38a1082),(294,p 0xa1082)] [])
theorem t29257_ok : checkTreeNode 12 85 9 [1,0,0,3,8,6,4,0,0,2,5] [] [] t29257 = true := by
  decide +kernel
def t29256 : CertTree := (.dual 8 [(1,p 0xbae520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t29256_ok : checkTreeNode 12 85 9 [1,0,8,3,0,6,4,0,0,2,5] [] [] t29256 = true := by
  decide +kernel
def t29255 : CertTree := (.advance 0 2 t54844)
theorem t29255_ok : checkTreeNode 12 85 9 [1,8,0,3,0,6,4,0,0,2,5] [] [] t29255 = true := by
  dsimp only [t29255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54844_ok]
  decide +kernel
def t29254 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29254_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,0,0,2,5] [8] [] t29254 = true := by
  decide +kernel
def t29253 : CertTree := (.branch false t54838 [(1,t54839),(2,t54840),(4,t54841),(6,t54842),(7,t54843)])
theorem t29253_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,0,0,6,2,5] [] [] t29253 = true := by
  dsimp only [t29253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54838_ok,t54839_ok,t54840_ok,t54841_ok,t54842_ok,t54843_ok]
  decide +kernel
def t29252 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29252_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,0,6,8,2,5] [] [] t29252 = true := by
  decide +kernel
def t29251 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c44829079a3082),(416,p 0xb96940b49c5a4c4482905922082),(1667,p 0x38a1082)] [])
theorem t29251_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,8,6,0,2,5] [] [] t29251 = true := by
  decide +kernel
def t29250 : CertTree := (.dual 9998 [(612,p 0xb96941728e610728839069a3082),(306,p 0xb96941120e60e72873906922082),(102,p 0x2e52503c739848a1082),(919,p 0x25290a1082)] [])
theorem t29250_ok : checkTreeNode 12 85 9 [1,0,0,3,8,4,0,6,0,2,5] [] [] t29250 = true := by
  decide +kernel
def t29249 : CertTree := (.dual 10002 [(417,p 0xb96941320e61e314818a3122082),(416,p 0xb96941120e61e314818a3122082),(417,p 0xb96941120e61e314814a3122082),(417,p 0xb94941120e61a294814a3122082)] [])
theorem t29249_ok : checkTreeNode 12 85 9 [1,0,8,3,0,4,0,6,0,2,5] [] [] t29249 = true := by
  decide +kernel
def t29248 : CertTree := (.advance 0 2 t54837)
theorem t29248_ok : checkTreeNode 12 85 9 [1,8,0,3,0,4,0,6,0,2,5] [] [] t29248 = true := by
  dsimp only [t29248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54837_ok]
  decide +kernel
def t29247 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29247_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,0,6,0,2,5] [8] [] t29247 = true := by
  decide +kernel
def t29246 : CertTree := (.conflictDup 5 7 8 10)
theorem t29246_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,0,8,2,5] [] [] t29246 = true := by
  decide +kernel
def t29245 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c44829079a3082),(416,p 0xb96940b49c5a4c4482905922082),(1667,p 0x38a1082)] [])
theorem t29245_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,8,0,2,5] [] [] t29245 = true := by
  decide +kernel
def t29244 : CertTree := (.dual 9999 [(588,p 0xbae5a0e290610828841079e3882),(1177,p 0x1744841c38a1082),(294,p 0xa1082)] [])
theorem t29244_ok : checkTreeNode 12 85 9 [1,0,0,3,8,4,6,0,0,2,5] [] [] t29244 = true := by
  decide +kernel
def t29243 : CertTree := (.dual 8 [(1,p 0xbae520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t29243_ok : checkTreeNode 12 85 9 [1,0,8,3,0,4,6,0,0,2,5] [] [] t29243 = true := by
  decide +kernel
def t29242 : CertTree := (.advance 0 2 t54836)
theorem t29242_ok : checkTreeNode 12 85 9 [1,8,0,3,0,4,6,0,0,2,5] [] [] t29242 = true := by
  dsimp only [t29242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54836_ok]
  decide +kernel
def t29241 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29241_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,6,0,0,2,5] [8] [] t29241 = true := by
  decide +kernel
def t14871 : CertTree := (.branch false t29254 [(1,t29255),(2,t29256),(4,t29257),(7,t29258),(8,t29259)])
theorem t14871_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,4,0,0,2,5] [] [] t14871 = true := by
  dsimp only [t14871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29254_ok,t29255_ok,t29256_ok,t29257_ok,t29258_ok,t29259_ok]
  decide +kernel
def t14870 : CertTree := (.advance 8 10 t29253)
theorem t14870_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,0,6,2,5] [] [] t14870 = true := by
  dsimp only [t14870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29253_ok]
  decide +kernel
def t14869 : CertTree := (.branch false t29247 [(1,t29248),(2,t29249),(4,t29250),(6,t29251),(8,t29252)])
theorem t14869_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,6,0,2,5] [] [] t14869 = true := by
  dsimp only [t14869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29247_ok,t29248_ok,t29249_ok,t29250_ok,t29251_ok,t29252_ok]
  decide +kernel
def t14868 : CertTree := (.branch false t29241 [(1,t29242),(2,t29243),(4,t29244),(7,t29245),(8,t29246)])
theorem t14868_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,6,0,0,2,5] [] [] t14868 = true := by
  dsimp only [t14868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29241_ok,t29242_ok,t29243_ok,t29244_ok,t29245_ok,t29246_ok]
  decide +kernel
def t6966 : CertTree := (.dual 48 [(2,p 0x5d34472906962882),(1,p 0x4d13c62905922082),(2,p 0x4513c62904922082),(3,p 0x44f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6966_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,4,6,2,5] [] [] t6966 = true := by
  decide +kernel
def t6965 : CertTree := (.dual 10004 [(741,p 0x172d281693934472906962882),(92,p 0x172d281693934472905922082),(186,p 0x172d281693913c62905922082),(648,p 0x631838a1082),(555,p 0xa1082)] [])
theorem t6965_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,6,4,0,2,5] [] [] t6965 = true := by
  decide +kernel
def t6964 : CertTree := (.dual 10002 [(417,p 0x172d282e51cc4482906962882),(416,p 0x172d282641cc3c62905922082),(417,p 0x172d282241cc3c62905922082),(833,p 0xa1082)] [])
theorem t6964_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,0,4,0,2,5] [] [] t6964 = true := by
  decide +kernel
def t6963 : CertTree := (.dual 9997 [(588,p 0x172d282e99062873106962882),(588,p 0x172d282688e62863105922082),(589,p 0x18c60a1082)] [])
theorem t6963_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,0,4,0,2,5] [] [] t6963 = true := by
  decide +kernel
def t6962 : CertTree := (.dual 10005 [(455,p 0x172d282e9a2414818a3162882),(909,p 0x172d282289a314814a3122082),(454,p 0x1118c60a1082)] [])
theorem t6962_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,0,4,0,2,5] [] [] t6962 = true := by
  decide +kernel
def t6961 : CertTree := (.conflictDup 0 2 9 11)
theorem t6961_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,0,4,0,2,5] [] [] t6961 = true := by
  decide +kernel
def t6960 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6960_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,4,0,2,5] [6] [] t6960 = true := by
  decide +kernel
def t6959 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t6959_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,0,6,2,5] [] [] t6959 = true := by
  decide +kernel
def t6958 : CertTree := (.dual 10004 [(741,p 0x172d281693934472906962882),(92,p 0x172d281693934472905922082),(186,p 0x172d281693913c62905922082),(648,p 0x631838a1082),(555,p 0xa1082)] [])
theorem t6958_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,6,0,2,5] [] [] t6958 = true := by
  decide +kernel
def t6957 : CertTree := (.advance 9 11 t14871)
theorem t6957_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,4,0,0,2,5] [] [] t6957 = true := by
  dsimp only [t6957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14871_ok]
  decide +kernel
def t6956 : CertTree := (.dual 20 [(1,p 0x175cb41c99062873106962882),(1,p 0x175ca41c88e62873106962882),(1,p 0x2a421018c60a1082),(1,p 0x18c60a1082)] [])
theorem t6956_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,4,0,0,2,5] [] [] t6956 = true := by
  decide +kernel
def t6955 : CertTree := (.dual 50 [(1,p 0x175cb41caa239481ca3162882),(2,p 0x175cb41c9a239481ca3162882),(1,p 0x175cb41c99e39481ca3162882),(3,p 0x2e890838f14a5122082)] [])
theorem t6955_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,4,0,0,2,5] [] [] t6955 = true := by
  decide +kernel
def t6954 : CertTree := (.conflictDup 0 2 9 11)
theorem t6954_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,4,0,0,2,5] [] [] t6954 = true := by
  decide +kernel
def t6953 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t6953_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,0,0,2,5] [6] [] t6953 = true := by
  decide +kernel
def t6952 : CertTree := (.advance 9 11 t14870)
theorem t6952_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,0,6,2,5] [] [] t6952 = true := by
  dsimp only [t6952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14870_ok]
  decide +kernel
def t6951 : CertTree := (.advance 9 11 t14869)
theorem t6951_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,6,0,2,5] [] [] t6951 = true := by
  dsimp only [t6951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14869_ok]
  decide +kernel
def t6950 : CertTree := (.advance 9 11 t14868)
theorem t6950_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,6,0,0,2,5] [] [] t6950 = true := by
  dsimp only [t6950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14868_ok]
  decide +kernel
def t6949 : CertTree := (.dual 10002 [(531,p 0x175d724e61072873906962882),(439,p 0x175d320e60e72873906962882),(151,p 0x1754739c48a1082),(19,p 0x5d31ce70a1082),(15,p 0x5531ce70a1082),(370,p 0x5511ce70a1082),(195,p 0x111ce70a1082),(337,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t6949_ok : checkTreeNode 12 85 7 [1,0,0,3,6,4,0,0,0,2,5] [] [] t6949 = true := by
  decide +kernel
def t6948 : CertTree := (.dual 10002 [(833,p 0x175d324e61e394818a3122082),(834,p 0xba6890730d18a4122082)] [])
theorem t6948_ok : checkTreeNode 12 85 7 [1,0,6,3,0,4,0,0,0,2,5] [] [] t6948 = true := by
  decide +kernel
def t6947 : CertTree := (.conflictDup 0 2 9 11)
theorem t6947_ok : checkTreeNode 12 85 7 [1,6,0,3,0,4,0,0,0,2,5] [] [] t6947 = true := by
  decide +kernel
def t6946 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t6946_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,0,0,2,5] [6] [] t6946 = true := by
  decide +kernel
def t2644 : CertTree := (.branch false t6960 [(1,t6961),(2,t6962),(4,t6963),(5,t6964),(6,t6965),(8,t6966)])
theorem t2644_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,4,0,2,5] [] [] t2644 = true := by
  dsimp only [t2644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6960_ok,t6961_ok,t6962_ok,t6963_ok,t6964_ok,t6965_ok,t6966_ok]
  decide +kernel
def t2643 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d34472906962882),(1,p 0xb96b50b5a45ad04d13c62905922082),(2,p 0xb96b50b5a45ad04513c62904922082),(3,p 0x5cb5a85ad244f34529038e1882),(1,p 0x2e5ad43cd14a50a1082),(15,p 0x5ad6)] [])
theorem t2643_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,4,5,2,0] [] [] t2643 = true := by
  decide +kernel
def t2642 : CertTree := (.dual 10000 [(682,p 0xb96b5172d281693934472906962882),(227,p 0xb96b5172d281493913c62905922082),(227,p 0xb96b51729281293913c62904922082),(228,p 0xb96b50731838a1082)] [])
theorem t2642_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,5,4,0,2,0] [] [] t2642 = true := by
  decide +kernel
def t2641 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2641_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,0,4,0,2,0] [] [] t2641 = true := by
  decide +kernel
def t2640 : CertTree := (.dual 10002 [(531,p 0xb96b5172d282e99062873106962882),(439,p 0xb96b5172d282688e62873106962882),(151,p 0xb96b51729281e68c628631048a1082),(19,p 0x2e5ad45c94a079a318a18c40a1082),(15,p 0x2e5ad45494a079a318a18c40a1082),(19,p 0xb96b50a4a479a318a18c40a1082),(351,p 0x172d6a14948f18c60a1082),(215,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t2640_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,0,4,0,2,0] [] [] t2640 = true := by
  decide +kernel
def t2639 : CertTree := (.dual 10001 [(60,p 0xb96b5172d282689e39481ca3162882),(181,p 0xb96b5172d282689e39481ca3122082),(964,p 0xb96b5172d282689e314814a3122082),(60,p 0xb96b51729282689e314814a3122082),(181,p 0xb96b51725282289e314814a3122082),(120,p 0x172d6a1694913cd14a4122082),(121,p 0x5cb5a84a5244f14a50e1882)] [])
theorem t2639_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,0,4,0,2,0] [] [] t2639 = true := by
  decide +kernel
def t2638 : CertTree := (.dual 8 [(1,p 0xb96b5172d282a89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t2638_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,0,4,0,2,0] [] [] t2638 = true := by
  decide +kernel
def t2637 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d34472906962882),(1,p 0x172d6a2e5a504d13c62905922082),(2,p 0x172d6a2e5a504513c62904922082),(3,p 0x5cb5a85a5244f34529038e1882),(1,p 0x2e5ad43cd14a50a1082),(15,p 0x5ad6)] [])
theorem t2637_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,4,0,2,0] [5] [] t2637 = true := by
  decide +kernel
def t2636 : CertTree := (.branch false t6953 [(1,t6954),(2,t6955),(4,t6956),(5,t6957),(7,t6958),(8,t6959)])
theorem t2636_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,0,0,2,5] [] [] t2636 = true := by
  dsimp only [t2636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6953_ok,t6954_ok,t6955_ok,t6956_ok,t6957_ok,t6958_ok,t6959_ok]
  decide +kernel
def t2635 : CertTree := (.dual 9999 [(435,p 0xb96b50b5a4b9683913c72905922082),(869,p 0xb96b50b5a4b9283913c62905922082),(870,p 0x172d6a16b48f2c529038a1082),(217,p 0x172d6a0a1082)] [])
theorem t2635_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,0,5,2,0] [] [] t2635 = true := by
  decide +kernel
def t2634 : CertTree := (.dual 10000 [(682,p 0xb96b5172d281693934472906962882),(227,p 0xb96b5172d281493913c62905922082),(227,p 0xb96b51729281293913c62904922082),(228,p 0xb96b50731838a1082)] [])
theorem t2634_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,5,0,2,0] [] [] t2634 = true := by
  decide +kernel
def t2633 : CertTree := (.dual 10002 [(278,p 0xb96b5175cb41c520c4472905922082),(1111,p 0xb96b51754941c420c3c72905922082),(139,p 0xb96b50a4a438a1082),(694,p 0x172d6a0a1082)] [])
theorem t2633_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,4,0,0,2,0] [] [] t2633 = true := by
  decide +kernel
def t2632 : CertTree := (.dual 10000 [(837,p 0xb96b5175cb41c99062873106962882),(44,p 0xb96b51754a41c78e62873105962882),(176,p 0xb96b5174c841c78e62873105922082),(309,p 0x5cb5a8525218c60a1082)] [])
theorem t2632_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,4,0,0,2,0] [] [] t2632 = true := by
  decide +kernel
def t2631 : CertTree := (.dual 10001 [(60,p 0xb96b5175c941c89e39481ca3162882),(181,p 0xb96b5175c941c89e39481ca3122082),(964,p 0xb96b5175c941c89e314814a3122082),(60,p 0xb96b51754941c89e314814a3122082),(181,p 0xb96b5174c841c89e314814a3122082),(120,p 0x5cb5a8ba2420e3cd14a4122082),(121,p 0x172d6a26890838f14a50e1882)] [])
theorem t2631_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,4,0,0,2,0] [] [] t2631 = true := by
  decide +kernel
def t2630 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t2630_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,4,0,0,2,0] [] [] t2630 = true := by
  decide +kernel
def t2629 : CertTree := (.dual 48 [(2,p 0x172d6a2eb9683934472906962882),(1,p 0x172d6a2eb9283913c62905922082),(2,p 0x172d6a2eb9083913c62904922082),(3,p 0x172d6a2e890838f34529038e1882),(1,p 0x172d6a10840d14a50a1082),(15,p 0x5ad6)] [])
theorem t2629_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,0,0,2,0] [5] [] t2629 = true := by
  decide +kernel
def t2628 : CertTree := (.branch false t6946 [(1,t6947),(2,t6948),(4,t6949),(6,t6950),(7,t6951),(8,t6952)])
theorem t2628_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,0,0,2,5] [] [] t2628 = true := by
  dsimp only [t2628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6946_ok,t6947_ok,t6948_ok,t6949_ok,t6950_ok,t6951_ok,t6952_ok]
  decide +kernel
def t2627 : CertTree := (.dual 10002 [(870,p 0xb96b50b5a4baa49cc3c72906922082),(434,p 0xb96b50b5a4ba239cc3c62904922082),(218,p 0x2e5ad42d691e39cc34629048a1082),(869,p 0x172d6a0a1082)] [])
theorem t2627_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,0,5,2,0] [] [] t2627 = true := by
  decide +kernel
def t2626 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2626_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,5,0,2,0] [] [] t2626 = true := by
  decide +kernel
def t2625 : CertTree := (.dual 10002 [(278,p 0xb96b5175cb41c520c4472905922082),(1111,p 0xb96b51754941c420c3c72905922082),(139,p 0xb96b50a4a438a1082),(694,p 0x172d6a0a1082)] [])
theorem t2625_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,5,0,0,2,0] [] [] t2625 = true := by
  decide +kernel
def t2624 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e614728839079a3082),(294,p 0xb96b5175d524e612728739069a3082),(294,p 0x5cb5a8ba688e730739438e1882),(294,p 0x5cb5a8ba678e730739438e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2624_ok : checkTreeNode 12 85 6 [1,0,0,3,5,4,0,0,0,2,0] [] [] t2624 = true := by
  decide +kernel
def t2623 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t2623_ok : checkTreeNode 12 85 6 [1,0,5,3,0,4,0,0,0,2,0] [] [] t2623 = true := by
  decide +kernel
def t2622 : CertTree := (.dual 9999 [(769,p 0xb96b5175d320e61e39482c418820c2),(769,p 0xb96b5175d120e61e394824418820c2),(3847,p 0x5ad6)] [])
theorem t2622_ok : checkTreeNode 12 85 6 [1,5,0,3,0,4,0,0,0,2,0] [] [] t2622 = true := by
  decide +kernel
def t2621 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc4472906962882),(1,p 0x172d6a2eba641cc3c62905922082),(2,p 0x172d6a2eba241cc3c62904922082),(3,p 0x172d6a2e8a239cc34529038e1882),(1,p 0x172d6a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t2621_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,0,0,2,0] [5] [] t2621 = true := by
  decide +kernel
def t811 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d320c51e6962882),(1,p 0x2e5ad45d74d11cc51a5922082),(2,p 0x2e5ad45d74511cc51a4922082),(3,p 0x2e5ad45d144f18c51638e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t811_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,0,0,2,0] [4] [] t811 = true := by
  decide +kernel
def t809 : CertTree := (.dual 10002 [(682,p 0x172d6a16b4975513c72905922082),(454,p 0x172d6a16b4974cf3c72905922082),(228,p 0x172d6a16b49744f3462905922082),(227,p 0x172d6a16b4953cf34629048a1082),(682,p 0xb96b50f18c60a1082)] [])
theorem t809_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,0,4,2,0] [] [] t809 = true := by
  decide +kernel
def t808 : CertTree := (.branch false t2637 [(1,t2638),(2,t2639),(4,t2640),(5,t2641),(6,t2642),(8,t2643),(10,t2644)])
theorem t808_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,4,0,2,0] [] [] t808 = true := by
  dsimp only [t808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2637_ok,t2638_ok,t2639_ok,t2640_ok,t2641_ok,t2642_ok,t2643_ok,t2644_ok]
  decide +kernel
def t807 : CertTree := (.branch false t2629 [(1,t2630),(2,t2631),(4,t2632),(5,t2633),(7,t2634),(8,t2635),(10,t2636)])
theorem t807_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,4,0,0,2,0] [] [] t807 = true := by
  dsimp only [t807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2629_ok,t2630_ok,t2631_ok,t2632_ok,t2633_ok,t2634_ok,t2635_ok,t2636_ok]
  decide +kernel
def t806 : CertTree := (.branch false t2621 [(1,t2622),(2,t2623),(4,t2624),(6,t2625),(7,t2626),(8,t2627),(10,t2628)])
theorem t806_ok : checkTreeNode 12 85 5 [1,0,0,3,0,4,0,0,0,2,0] [] [] t806 = true := by
  dsimp only [t806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2621_ok,t2622_ok,t2623_ok,t2624_ok,t2625_ok,t2626_ok,t2627_ok,t2628_ok]
  decide +kernel
end Pure12L85
