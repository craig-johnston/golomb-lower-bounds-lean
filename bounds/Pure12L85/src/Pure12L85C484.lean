import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159887 : CertTree := (.conflictDup 4 7 7 10)
theorem t159887_ok : checkTreeNode 12 85 13 [1,3,0,2,9,7,10,12,6,8,5] [] [] t159887 = true := by
  decide +kernel
def t159886 : CertTree := (.conflictDup 2 4 8 10)
theorem t159886_ok : checkTreeNode 12 85 13 [1,3,12,2,9,7,10,0,6,8,5] [] [] t159886 = true := by
  decide +kernel
def t159885 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159885_ok : checkTreeNode 12 85 13 [1,3,0,2,9,7,10,0,6,8,5] [12] [] t159885 = true := by
  decide +kernel
def t121212 : CertTree := (.branch false t159885 [(2,t159886),(7,t159887)])
theorem t121212_ok : checkTreeNode 12 85 12 [1,3,0,2,9,7,10,0,6,8,5] [] [] t121212 = true := by
  dsimp only [t121212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159885_ok,t159886_ok,t159887_ok]
  decide +kernel
def t84138 : CertTree := (.conflictDup 6 8 8 11)
theorem t84138_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,8,10,6,7,5] [] [] t84138 = true := by
  decide +kernel
def t84137 : CertTree := (.conflictDup 3 5 9 11)
theorem t84137_ok : checkTreeNode 12 85 11 [1,3,0,2,10,9,8,0,6,7,5] [] [] t84137 = true := by
  decide +kernel
def t84136 : CertTree := (.conflictDup 2 4 9 11)
theorem t84136_ok : checkTreeNode 12 85 11 [1,3,10,2,0,9,8,0,6,7,5] [] [] t84136 = true := by
  decide +kernel
def t84135 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84135_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,8,0,6,7,5] [10] [] t84135 = true := by
  decide +kernel
def t84134 : CertTree := (.conflictDup 5 7 8 11)
theorem t84134_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,10,9,6,7,5] [] [] t84134 = true := by
  decide +kernel
def t84133 : CertTree := (.conflictDup 3 5 9 11)
theorem t84133_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,0,9,6,7,5] [] [] t84133 = true := by
  decide +kernel
def t84132 : CertTree := (.conflictDup 2 4 9 11)
theorem t84132_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,0,9,6,7,5] [] [] t84132 = true := by
  decide +kernel
def t84131 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84131_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,0,9,6,7,5] [10] [] t84131 = true := by
  decide +kernel
def t84130 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84130_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,10,6,7,5] [] [] t84130 = true := by
  decide +kernel
def t84129 : CertTree := (.conflictDup 3 5 9 11)
theorem t84129_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,9,0,6,7,5] [] [] t84129 = true := by
  decide +kernel
def t84128 : CertTree := (.conflictDup 2 4 9 11)
theorem t84128_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,9,0,6,7,5] [] [] t84128 = true := by
  decide +kernel
def t84127 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84127_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,0,6,7,5] [10] [] t84127 = true := by
  decide +kernel
def t84126 : CertTree := (.conflictDup 6 8 8 11)
theorem t84126_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,10,9,6,8,5] [] [] t84126 = true := by
  decide +kernel
def t84125 : CertTree := (.conflictDup 3 6 8 11)
theorem t84125_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,0,9,6,8,5] [] [] t84125 = true := by
  decide +kernel
def t84124 : CertTree := (.conflictDup 1 3 9 11)
theorem t84124_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,0,9,6,8,5] [] [] t84124 = true := by
  decide +kernel
def t84123 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84123_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,0,9,6,8,5] [10] [] t84123 = true := by
  decide +kernel
def t84122 : CertTree := (.conflictDup 6 8 8 11)
theorem t84122_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,10,6,8,5] [] [] t84122 = true := by
  decide +kernel
def t84121 : CertTree := (.conflictDup 3 6 8 11)
theorem t84121_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,9,0,6,8,5] [] [] t84121 = true := by
  decide +kernel
def t84120 : CertTree := (.conflictDup 1 3 9 11)
theorem t84120_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,9,0,6,8,5] [] [] t84120 = true := by
  decide +kernel
def t84119 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84119_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,0,6,8,5] [10] [] t84119 = true := by
  decide +kernel
def t84118 : CertTree := (.conflictDup 4 6 7 9)
theorem t84118_ok : checkTreeNode 12 85 11 [1,3,0,2,9,7,0,10,6,8,5] [] [] t84118 = true := by
  decide +kernel
def t84117 : CertTree := (.advance 3 5 t121212)
theorem t84117_ok : checkTreeNode 12 85 11 [1,3,0,2,9,7,10,0,6,8,5] [] [] t84117 = true := by
  dsimp only [t84117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121212_ok]
  decide +kernel
def t84116 : CertTree := (.conflictDup 1 3 9 11)
theorem t84116_ok : checkTreeNode 12 85 11 [1,3,10,2,9,7,0,0,6,8,5] [] [] t84116 = true := by
  decide +kernel
def t84115 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t84115_ok : checkTreeNode 12 85 11 [1,3,0,2,9,7,0,0,6,8,5] [10] [] t84115 = true := by
  decide +kernel
def t84114 : CertTree := (.conflictDup 6 8 8 10)
theorem t84114_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,10,6,9,7,5] [] [] t84114 = true := by
  decide +kernel
def t84113 : CertTree := (.conflictDup 3 5 9 11)
theorem t84113_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,0,6,9,7,5] [] [] t84113 = true := by
  decide +kernel
def t84112 : CertTree := (.conflictDup 2 4 9 11)
theorem t84112_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,0,6,9,7,5] [] [] t84112 = true := by
  decide +kernel
def t84111 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84111_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,0,6,9,7,5] [10] [] t84111 = true := by
  decide +kernel
def t84110 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84110_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,6,8,10,7,5] [] [] t84110 = true := by
  decide +kernel
def t84109 : CertTree := (.conflictDup 3 5 9 11)
theorem t84109_ok : checkTreeNode 12 85 11 [1,3,0,2,10,9,6,8,0,7,5] [] [] t84109 = true := by
  decide +kernel
def t84108 : CertTree := (.conflictDup 2 4 9 11)
theorem t84108_ok : checkTreeNode 12 85 11 [1,3,10,2,0,9,6,8,0,7,5] [] [] t84108 = true := by
  decide +kernel
def t84107 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84107_ok : checkTreeNode 12 85 11 [1,3,0,2,0,9,6,8,0,7,5] [10] [] t84107 = true := by
  decide +kernel
def t84106 : CertTree := (.conflictDup 6 8 8 10)
theorem t84106_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,6,10,9,7,5] [] [] t84106 = true := by
  decide +kernel
def t84105 : CertTree := (.conflictDup 3 5 9 11)
theorem t84105_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,6,0,9,7,5] [] [] t84105 = true := by
  decide +kernel
def t84104 : CertTree := (.conflictDup 2 4 9 11)
theorem t84104_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,6,0,9,7,5] [] [] t84104 = true := by
  decide +kernel
def t84103 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84103_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,6,0,9,7,5] [10] [] t84103 = true := by
  decide +kernel
def t84102 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84102_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,6,9,10,7,5] [] [] t84102 = true := by
  decide +kernel
def t84101 : CertTree := (.conflictDup 3 5 9 11)
theorem t84101_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,6,9,0,7,5] [] [] t84101 = true := by
  decide +kernel
def t84100 : CertTree := (.conflictDup 2 4 9 11)
theorem t84100_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,6,9,0,7,5] [] [] t84100 = true := by
  decide +kernel
def t84099 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84099_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,6,9,0,7,5] [10] [] t84099 = true := by
  decide +kernel
def t48260 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t48260_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,8,9,6,7,5] [] [] t48260 = true := by
  decide +kernel
def t48259 : CertTree := (.branch false t84135 [(2,t84136),(4,t84137),(7,t84138)])
theorem t48259_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,8,0,6,7,5] [] [] t48259 = true := by
  dsimp only [t48259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84135_ok,t84136_ok,t84137_ok,t84138_ok]
  decide +kernel
def t48258 : CertTree := (.dual 9999 [(370,p 0x2e5a0e4c831439882c518828c2),(741,p 0x2e520e44731439882c518828c2)] [])
theorem t48258_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,8,0,6,7,5] [] [] t48258 = true := by
  decide +kernel
def t48257 : CertTree := (.conflictDup 1 3 9 11)
theorem t48257_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,8,0,6,7,5] [] [] t48257 = true := by
  decide +kernel
def t48256 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48256_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,8,0,6,7,5] [9] [] t48256 = true := by
  decide +kernel
def t48255 : CertTree := (.branch false t84131 [(2,t84132),(4,t84133),(6,t84134)])
theorem t48255_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,9,6,7,5] [] [] t48255 = true := by
  dsimp only [t48255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84131_ok,t84132_ok,t84133_ok,t84134_ok]
  decide +kernel
def t48254 : CertTree := (.branch false t84127 [(2,t84128),(4,t84129),(7,t84130)])
theorem t48254_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,9,0,6,7,5] [] [] t48254 = true := by
  dsimp only [t48254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84127_ok,t84128_ok,t84129_ok,t84130_ok]
  decide +kernel
def t48253 : CertTree := (.dual 9 [(1,p 0x2e990730739439c82c518828c2),(2,p 0x2239ce)] [])
theorem t48253_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,0,0,6,7,5] [] [] t48253 = true := by
  decide +kernel
def t48252 : CertTree := (.conflictDup 1 3 9 11)
theorem t48252_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,0,0,6,7,5] [] [] t48252 = true := by
  decide +kernel
def t48251 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48251_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,0,6,7,5] [9] [] t48251 = true := by
  decide +kernel
def t48250 : CertTree := (.branch false t84123 [(2,t84124),(4,t84125),(6,t84126)])
theorem t48250_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,9,6,8,5] [] [] t48250 = true := by
  dsimp only [t48250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84123_ok,t84124_ok,t84125_ok,t84126_ok]
  decide +kernel
def t48249 : CertTree := (.branch false t84119 [(2,t84120),(4,t84121),(7,t84122)])
theorem t48249_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,9,0,6,8,5] [] [] t48249 = true := by
  dsimp only [t48249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84119_ok,t84120_ok,t84121_ok,t84122_ok]
  decide +kernel
def t48248 : CertTree := (.branch false t84115 [(2,t84116),(6,t84117),(7,t84118)])
theorem t48248_ok : checkTreeNode 12 85 10 [1,3,0,2,9,7,0,0,6,8,5] [] [] t48248 = true := by
  dsimp only [t48248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84115_ok,t84116_ok,t84117_ok,t84118_ok]
  decide +kernel
def t48247 : CertTree := (.conflictDup 0 3 9 11)
theorem t48247_ok : checkTreeNode 12 85 10 [1,3,9,2,0,7,0,0,6,8,5] [] [] t48247 = true := by
  decide +kernel
def t48246 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48246_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,0,6,8,5] [9] [] t48246 = true := by
  decide +kernel
def t48245 : CertTree := (.branch false t84111 [(2,t84112),(4,t84113),(6,t84114)])
theorem t48245_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,6,9,7,5] [] [] t48245 = true := by
  dsimp only [t48245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84111_ok,t84112_ok,t84113_ok,t84114_ok]
  decide +kernel
def t48244 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e252622414834518828c2),(1,p 0x2e525025271a314824418820c2)] [])
theorem t48244_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,9,6,0,7,5] [] [] t48244 = true := by
  decide +kernel
def t48243 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t48243_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,0,6,0,7,5] [] [] t48243 = true := by
  decide +kernel
def t48242 : CertTree := (.conflictDup 1 3 9 11)
theorem t48242_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,0,6,0,7,5] [] [] t48242 = true := by
  decide +kernel
def t48241 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48241_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,6,0,7,5] [9] [] t48241 = true := by
  decide +kernel
def t48240 : CertTree := (.conflictDup 6 8 8 10)
theorem t48240_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,6,9,8,7,5] [] [] t48240 = true := by
  decide +kernel
def t48239 : CertTree := (.conflictDup 5 7 8 10)
theorem t48239_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,6,0,8,7,5] [] [] t48239 = true := by
  decide +kernel
def t48238 : CertTree := (.dual 9999 [(370,p 0x2e5a0e4c831439882c518828c2),(741,p 0x2e520e44731439882c518828c2)] [])
theorem t48238_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,6,0,8,7,5] [] [] t48238 = true := by
  decide +kernel
def t48237 : CertTree := (.conflictDup 1 3 9 11)
theorem t48237_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,6,0,8,7,5] [] [] t48237 = true := by
  decide +kernel
def t48236 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48236_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,6,0,8,7,5] [9] [] t48236 = true := by
  decide +kernel
def t48235 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t48235_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,6,8,9,7,5] [] [] t48235 = true := by
  decide +kernel
def t48234 : CertTree := (.branch false t84107 [(2,t84108),(4,t84109),(8,t84110)])
theorem t48234_ok : checkTreeNode 12 85 10 [1,3,0,2,0,9,6,8,0,7,5] [] [] t48234 = true := by
  dsimp only [t48234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84107_ok,t84108_ok,t84109_ok,t84110_ok]
  decide +kernel
def t48233 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t48233_ok : checkTreeNode 12 85 10 [1,3,0,2,9,0,6,8,0,7,5] [] [] t48233 = true := by
  decide +kernel
def t48232 : CertTree := (.conflictDup 1 3 9 11)
theorem t48232_ok : checkTreeNode 12 85 10 [1,3,9,2,0,0,6,8,0,7,5] [] [] t48232 = true := by
  decide +kernel
def t48231 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48231_ok : checkTreeNode 12 85 10 [1,3,0,2,0,0,6,8,0,7,5] [9] [] t48231 = true := by
  decide +kernel
def t48230 : CertTree := (.branch false t84103 [(2,t84104),(4,t84105),(7,t84106)])
theorem t48230_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,6,0,9,7,5] [] [] t48230 = true := by
  dsimp only [t48230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84103_ok,t84104_ok,t84105_ok,t84106_ok]
  decide +kernel
def t48229 : CertTree := (.branch false t84099 [(2,t84100),(4,t84101),(8,t84102)])
theorem t48229_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,6,9,0,7,5] [] [] t48229 = true := by
  dsimp only [t48229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84099_ok,t84100_ok,t84101_ok,t84102_ok]
  decide +kernel
def t48228 : CertTree := (.dual 9997 [(833,p 0x5d72907128308414420834618830c2),(834,p 0x264210)] [])
theorem t48228_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,6,0,0,7,5] [] [] t48228 = true := by
  decide +kernel
def t48227 : CertTree := (.conflictDup 1 3 9 11)
theorem t48227_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,6,0,0,7,5] [] [] t48227 = true := by
  decide +kernel
def t48226 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48226_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,6,0,0,7,5] [9] [] t48226 = true := by
  decide +kernel
def t24726 : CertTree := (.dual 9999 [(769,p 0x2689e31482c418820c2),(769,p 0x2689e314824418820c2),(770,p 0x1e6962948)] [])
theorem t24726_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,8,6,7,5] [] [] t24726 = true := by
  decide +kernel
def t24725 : CertTree := (.branch false t48256 [(2,t48257),(4,t48258),(5,t48259),(7,t48260)])
theorem t24725_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,8,0,6,7,5] [] [] t24725 = true := by
  dsimp only [t24725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48256_ok,t48257_ok,t48258_ok,t48259_ok,t48260_ok]
  decide +kernel
def t24724 : CertTree := (.branch false t48251 [(2,t48252),(4,t48253),(6,t48254),(7,t48255)])
theorem t24724_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,0,0,6,7,5] [] [] t24724 = true := by
  dsimp only [t24724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48251_ok,t48252_ok,t48253_ok,t48254_ok,t48255_ok]
  decide +kernel
def t24723 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t24723_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,0,0,6,7,5] [] [] t24723 = true := by
  decide +kernel
def t24722 : CertTree := (.conflictDup 0 3 9 11)
theorem t24722_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,0,0,6,7,5] [] [] t24722 = true := by
  decide +kernel
def t24721 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24721_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,0,6,7,5] [8] [] t24721 = true := by
  decide +kernel
def t24720 : CertTree := (.branch false t48246 [(2,t48247),(4,t48248),(6,t48249),(7,t48250)])
theorem t24720_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,0,6,8,5] [] [] t24720 = true := by
  dsimp only [t24720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48246_ok,t48247_ok,t48248_ok,t48249_ok,t48250_ok]
  decide +kernel
def t24719 : CertTree := (.dual 10002 [(286,p 0x172d4916a41728e626414834618830c2),(95,p 0x172d4916a41524e61e39482c418820c2),(762,p 0x172d4916a41320e61e31482c418820c2),(95,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t24719_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,8,6,0,5] [] [] t24719 = true := by
  decide +kernel
def t24718 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t24718_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,8,0,6,0,5] [] [] t24718 = true := by
  decide +kernel
def t24717 : CertTree := (.dual 9997 [(278,p 0x172d492eb94730939441c834618830c2),(555,p 0x172d492ea92730939439c834618830c2)] [])
theorem t24717_ok : checkTreeNode 12 85 9 [1,3,0,2,8,7,0,0,6,0,5] [] [] t24717 = true := by
  decide +kernel
def t24716 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t24716_ok : checkTreeNode 12 85 9 [1,3,8,2,0,7,0,0,6,0,5] [] [] t24716 = true := by
  decide +kernel
def t24715 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24715_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,0,6,0,5] [8] [] t24715 = true := by
  decide +kernel
def t24714 : CertTree := (.dual 10001 [(667,p 0x2a9a239482c518828c2),(666,p 0x2689a314824418820c2),(667,p 0x1a294a)] [])
theorem t24714_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,6,8,7,5] [] [] t24714 = true := by
  decide +kernel
def t24713 : CertTree := (.dual 16 [(1,p 0xb96940b49c9a2414834518828c2),(1,p 0xb94940949c89a314824418820c2)] [])
theorem t24713_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,8,6,0,7,5] [] [] t24713 = true := by
  decide +kernel
def t24712 : CertTree := (.branch false t48241 [(2,t48242),(4,t48243),(6,t48244),(8,t48245)])
theorem t24712_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,0,6,0,7,5] [] [] t24712 = true := by
  dsimp only [t24712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48241_ok,t48242_ok,t48243_ok,t48244_ok,t48245_ok]
  decide +kernel
def t24711 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24711_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,0,6,0,7,5] [] [] t24711 = true := by
  decide +kernel
def t24710 : CertTree := (.conflictDup 0 3 9 11)
theorem t24710_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,0,6,0,7,5] [] [] t24710 = true := by
  decide +kernel
def t24709 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24709_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,6,0,7,5] [8] [] t24709 = true := by
  decide +kernel
def t24708 : CertTree := (.branch false t48236 [(2,t48237),(4,t48238),(5,t48239),(7,t48240)])
theorem t24708_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,6,0,8,7,5] [] [] t24708 = true := by
  dsimp only [t24708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48236_ok,t48237_ok,t48238_ok,t48239_ok,t48240_ok]
  decide +kernel
def t24707 : CertTree := (.branch false t48231 [(2,t48232),(4,t48233),(5,t48234),(8,t48235)])
theorem t24707_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,6,8,0,7,5] [] [] t24707 = true := by
  dsimp only [t24707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48231_ok,t48232_ok,t48233_ok,t48234_ok,t48235_ok]
  decide +kernel
def t24706 : CertTree := (.branch false t48226 [(2,t48227),(4,t48228),(7,t48229),(8,t48230)])
theorem t24706_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,6,0,0,7,5] [] [] t24706 = true := by
  dsimp only [t24706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48226_ok,t48227_ok,t48228_ok,t48229_ok,t48230_ok]
  decide +kernel
def t24705 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24705_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,6,0,0,7,5] [] [] t24705 = true := by
  decide +kernel
def t24704 : CertTree := (.conflictDup 0 3 9 11)
theorem t24704_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,6,0,0,7,5] [] [] t24704 = true := by
  decide +kernel
def t24703 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24703_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,6,0,0,7,5] [8] [] t24703 = true := by
  decide +kernel
def t12013 : CertTree := (.branch false t24721 [(2,t24722),(4,t24723),(5,t24724),(6,t24725),(7,t24726)])
theorem t12013_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,0,6,7,5] [] [] t12013 = true := by
  dsimp only [t12013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24721_ok,t24722_ok,t24723_ok,t24724_ok,t24725_ok,t24726_ok]
  decide +kernel
def t12012 : CertTree := (.dual 10000 [(333,p 0x2e5a922d482e9a239482c518828c2),(334,p 0x2e5a922d482a99e39482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(1000,p 0x294a1a294a)] [])
theorem t12012_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,7,6,0,5] [] [] t12012 = true := by
  decide +kernel
def t12011 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t12011_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,7,0,6,0,5] [] [] t12011 = true := by
  decide +kernel
def t12010 : CertTree := (.branch false t24715 [(2,t24716),(4,t24717),(6,t24718),(7,t24719),(9,t24720)])
theorem t12010_ok : checkTreeNode 12 85 8 [1,3,0,2,0,7,0,0,6,0,5] [] [] t12010 = true := by
  dsimp only [t12010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24715_ok,t24716_ok,t24717_ok,t24718_ok,t24719_ok,t24720_ok]
  decide +kernel
def t12009 : CertTree := (.dual 10 [(1,p 0x2e5a925d54c8314398834518828c2)] [])
theorem t12009_ok : checkTreeNode 12 85 8 [1,3,0,2,7,0,0,0,6,0,5] [] [] t12009 = true := by
  decide +kernel
def t12008 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t12008_ok : checkTreeNode 12 85 8 [1,3,7,2,0,0,0,0,6,0,5] [] [] t12008 = true := by
  decide +kernel
def t12007 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t12007_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,0,6,0,5] [7] [] t12007 = true := by
  decide +kernel
def t12006 : CertTree := (.branch false t24709 [(2,t24710),(4,t24711),(5,t24712),(6,t24713),(8,t24714)])
theorem t12006_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,6,0,7,5] [] [] t12006 = true := by
  dsimp only [t12006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24709_ok,t24710_ok,t24711_ok,t24712_ok,t24713_ok,t24714_ok]
  decide +kernel
def t12005 : CertTree := (.dual 10000 [(333,p 0x2e5a922d482e9a239482c518828c2),(334,p 0x2e5a922d482a99e39482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(1000,p 0x294a1a294a)] [])
theorem t12005_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,6,7,0,5] [] [] t12005 = true := by
  decide +kernel
def t12004 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t12004_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,7,6,0,0,5] [] [] t12004 = true := by
  decide +kernel
def t12003 : CertTree := (.dual 25 [(1,p 0x2eb96941728e622414834618830c2),(1,p 0x2eb96941320e61e31482c418820c2),(1,p 0x2eb96941320e61e314824418820c2)] [])
theorem t12003_ok : checkTreeNode 12 85 8 [1,3,0,2,0,7,0,6,0,0,5] [] [] t12003 = true := by
  decide +kernel
def t12002 : CertTree := (.dual 10000 [(741,p 0x2eb9694154c831439882c518828c2),(370,p 0x2eb96941344831431882c518828c2),(741,p 0x5494a4318c)] [])
theorem t12002_ok : checkTreeNode 12 85 8 [1,3,0,2,7,0,0,6,0,0,5] [] [] t12002 = true := by
  decide +kernel
def t12001 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t12001_ok : checkTreeNode 12 85 8 [1,3,7,2,0,0,0,6,0,0,5] [] [] t12001 = true := by
  decide +kernel
def t12000 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t12000_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,6,0,0,5] [7] [] t12000 = true := by
  decide +kernel
def t11999 : CertTree := (.branch false t24703 [(2,t24704),(4,t24705),(5,t24706),(7,t24707),(8,t24708)])
theorem t11999_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,6,0,0,7,5] [] [] t11999 = true := by
  dsimp only [t11999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24703_ok,t24704_ok,t24705_ok,t24706_ok,t24707_ok,t24708_ok]
  decide +kernel
def t11998 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t11998_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,6,0,7,0,5] [] [] t11998 = true := by
  decide +kernel
def t11997 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t11997_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,6,7,0,0,5] [] [] t11997 = true := by
  decide +kernel
def t11996 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t11996_ok : checkTreeNode 12 85 8 [1,3,0,2,0,7,6,0,0,0,5] [] [] t11996 = true := by
  decide +kernel
def t11995 : CertTree := (.dual 9999 [(833,p 0x2ebae520e4c831439882c518828c2),(278,p 0x2ebaa4a0e44731439882c518828c2),(556,p 0x5494a4318c),(277,p 0x2a4a52)] [])
theorem t11995_ok : checkTreeNode 12 85 8 [1,3,0,2,7,0,6,0,0,0,5] [] [] t11995 = true := by
  decide +kernel
def t11994 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t11994_ok : checkTreeNode 12 85 8 [1,3,7,2,0,0,6,0,0,0,5] [] [] t11994 = true := by
  decide +kernel
def t11993 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t11993_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,6,0,0,0,5] [7] [] t11993 = true := by
  decide +kernel
def t4982 : CertTree := (.branch false t12007 [(2,t12008),(4,t12009),(5,t12010),(6,t12011),(7,t12012),(9,t12013)])
theorem t4982_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,0,6,0,5] [] [] t4982 = true := by
  dsimp only [t4982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12007_ok,t12008_ok,t12009_ok,t12010_ok,t12011_ok,t12012_ok,t12013_ok]
  decide +kernel
def t4981 : CertTree := (.branch false t12000 [(2,t12001),(4,t12002),(5,t12003),(6,t12004),(8,t12005),(9,t12006)])
theorem t4981_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,6,0,0,5] [] [] t4981 = true := by
  dsimp only [t4981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12000_ok,t12001_ok,t12002_ok,t12003_ok,t12004_ok,t12005_ok,t12006_ok]
  decide +kernel
def t4980 : CertTree := (.branch false t11993 [(2,t11994),(4,t11995),(5,t11996),(7,t11997),(8,t11998),(9,t11999)])
theorem t4980_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,6,0,0,0,5] [] [] t4980 = true := by
  dsimp only [t4980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11993_ok,t11994_ok,t11995_ok,t11996_ok,t11997_ok,t11998_ok,t11999_ok]
  decide +kernel
end Pure12L85
