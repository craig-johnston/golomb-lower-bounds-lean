import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207155 : CertTree := (.conflictDup 6 8 8 11)
theorem t207155_ok : checkTreeNode 12 85 15 [4,1,0,8,12,9,2,14,6,7,3] [] [] t207155 = true := by
  decide +kernel
def t207154 : CertTree := (.conflictDup 1 4 4 7)
theorem t207154_ok : checkTreeNode 12 85 15 [4,1,14,8,12,9,2,0,6,7,3] [] [] t207154 = true := by
  decide +kernel
def t207153 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207153_ok : checkTreeNode 12 85 15 [4,1,0,8,12,9,2,0,6,7,3] [14] [] t207153 = true := by
  decide +kernel
def t199151 : CertTree := (.branch false t207153 [(2,t207154),(7,t207155)])
theorem t199151_ok : checkTreeNode 12 85 14 [4,1,0,8,12,9,2,0,6,7,3] [] [] t199151 = true := by
  dsimp only [t199151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207153_ok,t207154_ok,t207155_ok]
  decide +kernel
def t199150 : CertTree := (.conflictDup 4 6 7 9)
theorem t199150_ok : checkTreeNode 12 85 14 [4,1,0,10,12,7,2,13,6,8,3] [] [] t199150 = true := by
  decide +kernel
def t199149 : CertTree := (.conflictDup 1 3 8 10)
theorem t199149_ok : checkTreeNode 12 85 14 [4,1,13,10,12,7,2,0,6,8,3] [] [] t199149 = true := by
  decide +kernel
def t199148 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199148_ok : checkTreeNode 12 85 14 [4,1,0,10,12,7,2,0,6,8,3] [13] [] t199148 = true := by
  decide +kernel
def t199147 : CertTree := (.conflictDup 4 6 7 9)
theorem t199147_ok : checkTreeNode 12 85 14 [4,1,0,7,9,10,2,13,6,8,3] [] [] t199147 = true := by
  decide +kernel
def t199146 : CertTree := (.conflictDup 1 3 8 10)
theorem t199146_ok : checkTreeNode 12 85 14 [4,1,13,7,9,10,2,0,6,8,3] [] [] t199146 = true := by
  decide +kernel
def t199145 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199145_ok : checkTreeNode 12 85 14 [4,1,0,7,9,10,2,0,6,8,3] [13] [] t199145 = true := by
  decide +kernel
def t199144 : CertTree := (.conflictDup 3 6 7 10)
theorem t199144_ok : checkTreeNode 12 85 14 [4,1,0,11,12,6,2,13,9,7,3] [] [] t199144 = true := by
  decide +kernel
def t199143 : CertTree := (.conflictDup 0 3 4 6)
theorem t199143_ok : checkTreeNode 12 85 14 [4,1,13,11,12,6,2,0,9,7,3] [] [] t199143 = true := by
  decide +kernel
def t199142 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199142_ok : checkTreeNode 12 85 14 [4,1,0,11,12,6,2,0,9,7,3] [13] [] t199142 = true := by
  decide +kernel
def t181212 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181212_ok : checkTreeNode 12 85 13 [4,1,0,8,0,9,2,12,6,7,3] [] [] t181212 = true := by
  decide +kernel
def t181211 : CertTree := (.advance 8 10 t199151)
theorem t181211_ok : checkTreeNode 12 85 13 [4,1,0,8,12,9,2,0,6,7,3] [] [] t181211 = true := by
  dsimp only [t181211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199151_ok]
  decide +kernel
def t181210 : CertTree := (.conflictDup 1 3 8 10)
theorem t181210_ok : checkTreeNode 12 85 13 [4,1,12,8,0,9,2,0,6,7,3] [] [] t181210 = true := by
  decide +kernel
def t181209 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181209_ok : checkTreeNode 12 85 13 [4,1,0,8,0,9,2,0,6,7,3] [12] [] t181209 = true := by
  decide +kernel
def t181208 : CertTree := (.conflictDup 6 8 8 10)
theorem t181208_ok : checkTreeNode 12 85 13 [4,1,0,10,0,7,2,12,6,8,3] [] [] t181208 = true := by
  decide +kernel
def t181207 : CertTree := (.branch false t199148 [(2,t199149),(7,t199150)])
theorem t181207_ok : checkTreeNode 12 85 13 [4,1,0,10,12,7,2,0,6,8,3] [] [] t181207 = true := by
  dsimp only [t181207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199148_ok,t199149_ok,t199150_ok]
  decide +kernel
def t181206 : CertTree := (.conflictDup 0 3 8 11)
theorem t181206_ok : checkTreeNode 12 85 13 [4,1,12,10,0,7,2,0,6,8,3] [] [] t181206 = true := by
  decide +kernel
def t181205 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181205_ok : checkTreeNode 12 85 13 [4,1,0,10,0,7,2,0,6,8,3] [12] [] t181205 = true := by
  decide +kernel
def t181204 : CertTree := (.branch false t199145 [(2,t199146),(7,t199147)])
theorem t181204_ok : checkTreeNode 12 85 13 [4,1,0,7,9,10,2,0,6,8,3] [] [] t181204 = true := by
  dsimp only [t181204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199145_ok,t199146_ok,t199147_ok]
  decide +kernel
def t181203 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181203_ok : checkTreeNode 12 85 13 [4,1,0,11,0,6,2,12,9,7,3] [] [] t181203 = true := by
  decide +kernel
def t181202 : CertTree := (.branch false t199142 [(2,t199143),(7,t199144)])
theorem t181202_ok : checkTreeNode 12 85 13 [4,1,0,11,12,6,2,0,9,7,3] [] [] t181202 = true := by
  dsimp only [t181202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199142_ok,t199143_ok,t199144_ok]
  decide +kernel
def t181201 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t181201_ok : checkTreeNode 12 85 13 [4,1,12,11,0,6,2,0,9,7,3] [] [] t181201 = true := by
  decide +kernel
def t181200 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181200_ok : checkTreeNode 12 85 13 [4,1,0,11,0,6,2,0,9,7,3] [12] [] t181200 = true := by
  decide +kernel
def t181199 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t181199_ok : checkTreeNode 12 85 13 [4,1,0,9,0,6,2,12,11,7,3] [] [] t181199 = true := by
  decide +kernel
def t181198 : CertTree := (.conflictDup 3 5 8 11)
theorem t181198_ok : checkTreeNode 12 85 13 [4,1,0,9,12,6,2,0,11,7,3] [] [] t181198 = true := by
  decide +kernel
def t181197 : CertTree := (.conflictDup 2 4 8 11)
theorem t181197_ok : checkTreeNode 12 85 13 [4,1,12,9,0,6,2,0,11,7,3] [] [] t181197 = true := by
  decide +kernel
def t181196 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181196_ok : checkTreeNode 12 85 13 [4,1,0,9,0,6,2,0,11,7,3] [12] [] t181196 = true := by
  decide +kernel
def t150209 : CertTree := (.conflictDup 6 8 8 10)
theorem t150209_ok : checkTreeNode 12 85 12 [4,1,0,9,8,0,2,11,6,7,3] [] [] t150209 = true := by
  decide +kernel
def t150208 : CertTree := (.conflictDup 5 7 8 10)
theorem t150208_ok : checkTreeNode 12 85 12 [4,1,0,9,8,11,2,0,6,7,3] [] [] t150208 = true := by
  decide +kernel
def t150207 : CertTree := (.conflictDup 0 3 8 11)
theorem t150207_ok : checkTreeNode 12 85 12 [4,1,11,9,8,0,2,0,6,7,3] [] [] t150207 = true := by
  decide +kernel
def t150206 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150206_ok : checkTreeNode 12 85 12 [4,1,0,9,8,0,2,0,6,7,3] [11] [] t150206 = true := by
  decide +kernel
def t150205 : CertTree := (.branch false t181209 [(2,t181210),(4,t181211),(7,t181212)])
theorem t150205_ok : checkTreeNode 12 85 12 [4,1,0,8,0,9,2,0,6,7,3] [] [] t150205 = true := by
  dsimp only [t150205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181209_ok,t181210_ok,t181211_ok,t181212_ok]
  decide +kernel
def t150204 : CertTree := (.conflictDup 6 8 8 10)
theorem t150204_ok : checkTreeNode 12 85 12 [4,1,0,8,9,0,2,11,6,7,3] [] [] t150204 = true := by
  decide +kernel
def t150203 : CertTree := (.conflictDup 5 7 8 10)
theorem t150203_ok : checkTreeNode 12 85 12 [4,1,0,8,9,11,2,0,6,7,3] [] [] t150203 = true := by
  decide +kernel
def t150202 : CertTree := (.conflictDup 0 3 8 11)
theorem t150202_ok : checkTreeNode 12 85 12 [4,1,11,8,9,0,2,0,6,7,3] [] [] t150202 = true := by
  decide +kernel
def t150201 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150201_ok : checkTreeNode 12 85 12 [4,1,0,8,9,0,2,0,6,7,3] [11] [] t150201 = true := by
  decide +kernel
def t150200 : CertTree := (.branch false t181205 [(2,t181206),(4,t181207),(7,t181208)])
theorem t150200_ok : checkTreeNode 12 85 12 [4,1,0,10,0,7,2,0,6,8,3] [] [] t150200 = true := by
  dsimp only [t150200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181205_ok,t181206_ok,t181207_ok,t181208_ok]
  decide +kernel
def t150199 : CertTree := (.advance 5 7 t181204)
theorem t150199_ok : checkTreeNode 12 85 12 [4,1,0,7,9,10,2,0,6,8,3] [] [] t150199 = true := by
  dsimp only [t150199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181204_ok]
  decide +kernel
def t150198 : CertTree := (.conflictDup 5 8 8 11)
theorem t150198_ok : checkTreeNode 12 85 12 [4,1,0,0,0,6,2,11,9,7,3] [] [] t150198 = true := by
  decide +kernel
def t150197 : CertTree := (.conflictDup 4 7 8 11)
theorem t150197_ok : checkTreeNode 12 85 12 [4,1,0,0,11,6,2,0,9,7,3] [] [] t150197 = true := by
  decide +kernel
def t150196 : CertTree := (.branch false t181200 [(2,t181201),(4,t181202),(7,t181203)])
theorem t150196_ok : checkTreeNode 12 85 12 [4,1,0,11,0,6,2,0,9,7,3] [] [] t150196 = true := by
  dsimp only [t150196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181200_ok,t181201_ok,t181202_ok,t181203_ok]
  decide +kernel
def t150195 : CertTree := (.conflictDup 0 3 8 10)
theorem t150195_ok : checkTreeNode 12 85 12 [4,1,11,0,0,6,2,0,9,7,3] [] [] t150195 = true := by
  decide +kernel
def t150194 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t150194_ok : checkTreeNode 12 85 12 [4,1,0,0,0,6,2,0,9,7,3] [11] [] t150194 = true := by
  decide +kernel
def t150193 : CertTree := (.branch false t181196 [(2,t181197),(4,t181198),(7,t181199)])
theorem t150193_ok : checkTreeNode 12 85 12 [4,1,0,9,0,6,2,0,11,7,3] [] [] t150193 = true := by
  dsimp only [t150193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181196_ok,t181197_ok,t181198_ok,t181199_ok]
  decide +kernel
def t150192 : CertTree := (.dual 10001 [(141,p 0x5cb4a05a4e2d262641483c718838c2),(704,p 0x5cb4a05a4e25262239482c518820c2),(1127,p 0x4a5214a50e18c4)] [])
theorem t150192_ok : checkTreeNode 12 85 12 [4,1,0,9,0,6,2,11,0,7,3] [] [] t150192 = true := by
  decide +kernel
def t150191 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2)] [])
theorem t150191_ok : checkTreeNode 12 85 12 [4,1,0,9,11,6,2,0,0,7,3] [] [] t150191 = true := by
  decide +kernel
def t150190 : CertTree := (.dual 9998 [(227,p 0x5d72d0716831320a40e51872883942),(1137,p 0xba64a0e21061e2948),(454,p 0x5d121071a2948)] [])
theorem t150190_ok : checkTreeNode 12 85 12 [4,1,11,9,0,6,2,0,0,7,3] [] [] t150190 = true := by
  decide +kernel
def t150189 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150189_ok : checkTreeNode 12 85 12 [4,1,0,9,0,6,2,0,0,7,3] [11] [] t150189 = true := by
  decide +kernel
def t110770 : CertTree := (.branch false t150206 [(2,t150207),(5,t150208),(7,t150209)])
theorem t110770_ok : checkTreeNode 12 85 11 [4,1,0,9,8,0,2,0,6,7,3] [] [] t110770 = true := by
  dsimp only [t110770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150206_ok,t150207_ok,t150208_ok,t150209_ok]
  decide +kernel
def t110769 : CertTree := (.advance 5 7 t150205)
theorem t110769_ok : checkTreeNode 12 85 11 [4,1,0,8,0,9,2,0,6,7,3] [] [] t110769 = true := by
  dsimp only [t110769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150205_ok]
  decide +kernel
def t110768 : CertTree := (.branch false t150201 [(2,t150202),(5,t150203),(7,t150204)])
theorem t110768_ok : checkTreeNode 12 85 11 [4,1,0,8,9,0,2,0,6,7,3] [] [] t110768 = true := by
  dsimp only [t110768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150201_ok,t150202_ok,t150203_ok,t150204_ok]
  decide +kernel
def t110767 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t110767_ok : checkTreeNode 12 85 11 [4,1,0,0,0,7,2,10,6,8,3] [] [] t110767 = true := by
  decide +kernel
def t110766 : CertTree := (.conflictDup 4 6 8 11)
theorem t110766_ok : checkTreeNode 12 85 11 [4,1,0,0,10,7,2,0,6,8,3] [] [] t110766 = true := by
  decide +kernel
def t110765 : CertTree := (.advance 9 11 t150200)
theorem t110765_ok : checkTreeNode 12 85 11 [4,1,0,10,0,7,2,0,6,8,3] [] [] t110765 = true := by
  dsimp only [t110765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150200_ok]
  decide +kernel
def t110764 : CertTree := (.conflictDup 1 3 9 11)
theorem t110764_ok : checkTreeNode 12 85 11 [4,1,10,0,0,7,2,0,6,8,3] [] [] t110764 = true := by
  decide +kernel
def t110763 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t110763_ok : checkTreeNode 12 85 11 [4,1,0,0,0,7,2,0,6,8,3] [10] [] t110763 = true := by
  decide +kernel
def t110762 : CertTree := (.conflictDup 3 5 7 9)
theorem t110762_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,2,10,6,8,3] [] [] t110762 = true := by
  decide +kernel
def t110761 : CertTree := (.conflictDup 4 6 8 11)
theorem t110761_ok : checkTreeNode 12 85 11 [4,1,0,9,7,10,2,0,6,8,3] [] [] t110761 = true := by
  decide +kernel
def t110760 : CertTree := (.conflictDup 1 3 9 11)
theorem t110760_ok : checkTreeNode 12 85 11 [4,1,10,9,7,0,2,0,6,8,3] [] [] t110760 = true := by
  decide +kernel
def t110759 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110759_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,2,0,6,8,3] [10] [] t110759 = true := by
  decide +kernel
def t110758 : CertTree := (.conflictDup 3 5 7 9)
theorem t110758_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,2,10,6,8,3] [] [] t110758 = true := by
  decide +kernel
def t110757 : CertTree := (.advance 9 11 t150199)
theorem t110757_ok : checkTreeNode 12 85 11 [4,1,0,7,9,10,2,0,6,8,3] [] [] t110757 = true := by
  dsimp only [t110757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150199_ok]
  decide +kernel
def t110756 : CertTree := (.conflictDup 1 3 9 11)
theorem t110756_ok : checkTreeNode 12 85 11 [4,1,10,7,9,0,2,0,6,8,3] [] [] t110756 = true := by
  decide +kernel
def t110755 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110755_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,2,0,6,8,3] [10] [] t110755 = true := by
  decide +kernel
def t110754 : CertTree := (.branch false t150194 [(2,t150195),(3,t150196),(4,t150197),(7,t150198)])
theorem t110754_ok : checkTreeNode 12 85 11 [4,1,0,0,0,6,2,0,9,7,3] [] [] t110754 = true := by
  dsimp only [t110754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150194_ok,t150195_ok,t150196_ok,t150197_ok,t150198_ok]
  decide +kernel
def t110753 : CertTree := (.branch false t150189 [(2,t150190),(4,t150191),(7,t150192),(8,t150193)])
theorem t110753_ok : checkTreeNode 12 85 11 [4,1,0,9,0,6,2,0,0,7,3] [] [] t110753 = true := by
  dsimp only [t110753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150189_ok,t150190_ok,t150191_ok,t150192_ok,t150193_ok]
  decide +kernel
def t72753 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72753_ok : checkTreeNode 12 85 10 [4,1,0,0,8,0,2,9,6,7,3] [] [] t72753 = true := by
  decide +kernel
def t72752 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t72752_ok : checkTreeNode 12 85 10 [4,1,0,0,8,9,2,0,6,7,3] [] [] t72752 = true := by
  decide +kernel
def t72751 : CertTree := (.advance 9 11 t110770)
theorem t72751_ok : checkTreeNode 12 85 10 [4,1,0,9,8,0,2,0,6,7,3] [] [] t72751 = true := by
  dsimp only [t72751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110770_ok]
  decide +kernel
def t72750 : CertTree := (.conflictDup 1 3 9 11)
theorem t72750_ok : checkTreeNode 12 85 10 [4,1,9,0,8,0,2,0,6,7,3] [] [] t72750 = true := by
  decide +kernel
def t72749 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72749_ok : checkTreeNode 12 85 10 [4,1,0,0,8,0,2,0,6,7,3] [9] [] t72749 = true := by
  decide +kernel
def t72748 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72748_ok : checkTreeNode 12 85 10 [4,1,0,8,0,0,2,9,6,7,3] [] [] t72748 = true := by
  decide +kernel
def t72747 : CertTree := (.advance 9 11 t110769)
theorem t72747_ok : checkTreeNode 12 85 10 [4,1,0,8,0,9,2,0,6,7,3] [] [] t72747 = true := by
  dsimp only [t72747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110769_ok]
  decide +kernel
def t72746 : CertTree := (.advance 9 11 t110768)
theorem t72746_ok : checkTreeNode 12 85 10 [4,1,0,8,9,0,2,0,6,7,3] [] [] t72746 = true := by
  dsimp only [t72746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110768_ok]
  decide +kernel
def t72745 : CertTree := (.conflictDup 1 3 9 11)
theorem t72745_ok : checkTreeNode 12 85 10 [4,1,9,8,0,0,2,0,6,7,3] [] [] t72745 = true := by
  decide +kernel
def t72744 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72744_ok : checkTreeNode 12 85 10 [4,1,0,8,0,0,2,0,6,7,3] [9] [] t72744 = true := by
  decide +kernel
def t72743 : CertTree := (.branch false t110763 [(2,t110764),(3,t110765),(4,t110766),(7,t110767)])
theorem t72743_ok : checkTreeNode 12 85 10 [4,1,0,0,0,7,2,0,6,8,3] [] [] t72743 = true := by
  dsimp only [t72743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110763_ok,t110764_ok,t110765_ok,t110766_ok,t110767_ok]
  decide +kernel
def t72742 : CertTree := (.conflictDup 6 8 9 11)
theorem t72742_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,2,9,6,8,3] [] [] t72742 = true := by
  decide +kernel
def t72741 : CertTree := (.conflictDup 5 7 9 11)
theorem t72741_ok : checkTreeNode 12 85 10 [4,1,0,0,7,9,2,0,6,8,3] [] [] t72741 = true := by
  decide +kernel
def t72740 : CertTree := (.branch false t110759 [(2,t110760),(5,t110761),(7,t110762)])
theorem t72740_ok : checkTreeNode 12 85 10 [4,1,0,9,7,0,2,0,6,8,3] [] [] t72740 = true := by
  dsimp only [t72740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110759_ok,t110760_ok,t110761_ok,t110762_ok]
  decide +kernel
def t72739 : CertTree := (.conflictDup 0 3 8 10)
theorem t72739_ok : checkTreeNode 12 85 10 [4,1,9,0,7,0,2,0,6,8,3] [] [] t72739 = true := by
  decide +kernel
def t72738 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72738_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,2,0,6,8,3] [9] [] t72738 = true := by
  decide +kernel
def t72737 : CertTree := (.conflictDup 6 8 9 11)
theorem t72737_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,2,9,6,8,3] [] [] t72737 = true := by
  decide +kernel
def t72736 : CertTree := (.conflictDup 5 7 9 11)
theorem t72736_ok : checkTreeNode 12 85 10 [4,1,0,7,0,9,2,0,6,8,3] [] [] t72736 = true := by
  decide +kernel
def t72735 : CertTree := (.branch false t110755 [(2,t110756),(5,t110757),(7,t110758)])
theorem t72735_ok : checkTreeNode 12 85 10 [4,1,0,7,9,0,2,0,6,8,3] [] [] t72735 = true := by
  dsimp only [t72735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110755_ok,t110756_ok,t110757_ok,t110758_ok]
  decide +kernel
def t72734 : CertTree := (.conflictDup 1 4 8 11)
theorem t72734_ok : checkTreeNode 12 85 10 [4,1,9,7,0,0,2,0,6,8,3] [] [] t72734 = true := by
  decide +kernel
def t72733 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72733_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,2,0,6,8,3] [9] [] t72733 = true := by
  decide +kernel
def t72732 : CertTree := (.advance 9 11 t110754)
theorem t72732_ok : checkTreeNode 12 85 10 [4,1,0,0,0,6,2,0,9,7,3] [] [] t72732 = true := by
  dsimp only [t72732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110754_ok]
  decide +kernel
def t72731 : CertTree := (.dual 25 [(2,p 0xb96940b49c524c44f2c518820c2),(3,p 0x4a522c91c318818c2),(4,p 0x162108)] [])
theorem t72731_ok : checkTreeNode 12 85 10 [4,1,0,0,0,6,2,9,0,7,3] [] [] t72731 = true := by
  decide +kernel
def t72730 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d061482913c718830c2),(2,p 0x2e890838b1c318818c2)] [])
theorem t72730_ok : checkTreeNode 12 85 10 [4,1,0,0,9,6,2,0,0,7,3] [] [] t72730 = true := by
  decide +kernel
def t72729 : CertTree := (.advance 9 11 t110753)
theorem t72729_ok : checkTreeNode 12 85 10 [4,1,0,9,0,6,2,0,0,7,3] [] [] t72729 = true := by
  dsimp only [t72729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110753_ok]
  decide +kernel
def t72728 : CertTree := (.conflictDup 1 3 9 11)
theorem t72728_ok : checkTreeNode 12 85 10 [4,1,9,0,0,6,2,0,0,7,3] [] [] t72728 = true := by
  decide +kernel
def t72727 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72727_ok : checkTreeNode 12 85 10 [4,1,0,0,0,6,2,0,0,7,3] [9] [] t72727 = true := by
  decide +kernel
def t39305 : CertTree := (.conflictDup 6 8 9 11)
theorem t39305_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,2,8,6,7,3] [] [] t39305 = true := by
  decide +kernel
def t39304 : CertTree := (.conflictDup 5 7 9 11)
theorem t39304_ok : checkTreeNode 12 85 9 [4,1,0,0,0,8,2,0,6,7,3] [] [] t39304 = true := by
  decide +kernel
def t39303 : CertTree := (.branch false t72749 [(2,t72750),(3,t72751),(5,t72752),(7,t72753)])
theorem t39303_ok : checkTreeNode 12 85 9 [4,1,0,0,8,0,2,0,6,7,3] [] [] t39303 = true := by
  dsimp only [t39303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72749_ok,t72750_ok,t72751_ok,t72752_ok,t72753_ok]
  decide +kernel
def t39302 : CertTree := (.branch false t72744 [(2,t72745),(4,t72746),(5,t72747),(7,t72748)])
theorem t39302_ok : checkTreeNode 12 85 9 [4,1,0,8,0,0,2,0,6,7,3] [] [] t39302 = true := by
  dsimp only [t39302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72744_ok,t72745_ok,t72746_ok,t72747_ok,t72748_ok]
  decide +kernel
def t39301 : CertTree := (.conflictDup 0 3 8 10)
theorem t39301_ok : checkTreeNode 12 85 9 [4,1,8,0,0,0,2,0,6,7,3] [] [] t39301 = true := by
  decide +kernel
def t39300 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39300_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,2,0,6,7,3] [8] [] t39300 = true := by
  decide +kernel
def t39299 : CertTree := (.advance 5 7 t72743)
theorem t39299_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,2,0,6,8,3] [] [] t39299 = true := by
  dsimp only [t39299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72743_ok]
  decide +kernel
def t39298 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t39298_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,2,8,6,0,3] [] [] t39298 = true := by
  decide +kernel
def t39297 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t39297_ok : checkTreeNode 12 85 9 [4,1,0,0,8,7,2,0,6,0,3] [] [] t39297 = true := by
  decide +kernel
def t39296 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t39296_ok : checkTreeNode 12 85 9 [4,1,0,8,0,7,2,0,6,0,3] [] [] t39296 = true := by
  decide +kernel
def t39295 : CertTree := (.conflictDup 1 3 5 7)
theorem t39295_ok : checkTreeNode 12 85 9 [4,1,8,0,0,7,2,0,6,0,3] [] [] t39295 = true := by
  decide +kernel
def t39294 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t39294_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,2,0,6,0,3] [8] [] t39294 = true := by
  decide +kernel
def t39293 : CertTree := (.branch false t72738 [(2,t72739),(3,t72740),(5,t72741),(7,t72742)])
theorem t39293_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,2,0,6,8,3] [] [] t39293 = true := by
  dsimp only [t39293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72738_ok,t72739_ok,t72740_ok,t72741_ok,t72742_ok]
  decide +kernel
def t39292 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t39292_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,2,8,6,0,3] [] [] t39292 = true := by
  decide +kernel
def t39291 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t39291_ok : checkTreeNode 12 85 9 [4,1,0,0,7,8,2,0,6,0,3] [] [] t39291 = true := by
  decide +kernel
def t39290 : CertTree := (.dual 5000 [(30,p 0x172d492e5a0e5c931441883c718838c2),(359,p 0x172d492e5a0e4c8314398834518828c2),(120,p 0x172d49264a0e44731439882c518820c2)] [])
theorem t39290_ok : checkTreeNode 12 85 9 [4,1,0,8,7,0,2,0,6,0,3] [] [] t39290 = true := by
  decide +kernel
def t39289 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t39289_ok : checkTreeNode 12 85 9 [4,1,8,0,7,0,2,0,6,0,3] [] [] t39289 = true := by
  decide +kernel
def t39288 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39288_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,2,0,6,0,3] [8] [] t39288 = true := by
  decide +kernel
def t39287 : CertTree := (.branch false t72733 [(2,t72734),(4,t72735),(5,t72736),(7,t72737)])
theorem t39287_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,2,0,6,8,3] [] [] t39287 = true := by
  dsimp only [t39287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72733_ok,t72734_ok,t72735_ok,t72736_ok,t72737_ok]
  decide +kernel
def t39286 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t39286_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,2,8,6,0,3] [] [] t39286 = true := by
  decide +kernel
def t39285 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t39285_ok : checkTreeNode 12 85 9 [4,1,0,7,0,8,2,0,6,0,3] [] [] t39285 = true := by
  decide +kernel
def t39284 : CertTree := (.dual 10000 [(769,p 0x172d492e5a0e4c8314398834518828c2),(385,p 0x172d49264a0e3c7314398824418820c2)] [])
theorem t39284_ok : checkTreeNode 12 85 9 [4,1,0,7,8,0,2,0,6,0,3] [] [] t39284 = true := by
  decide +kernel
def t39283 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t39283_ok : checkTreeNode 12 85 9 [4,1,8,7,0,0,2,0,6,0,3] [] [] t39283 = true := by
  decide +kernel
def t39282 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t39282_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,2,0,6,0,3] [8] [] t39282 = true := by
  decide +kernel
def t39281 : CertTree := (.branch false t72727 [(2,t72728),(3,t72729),(4,t72730),(7,t72731),(8,t72732)])
theorem t39281_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,2,0,0,7,3] [] [] t39281 = true := by
  dsimp only [t39281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72727_ok,t72728_ok,t72729_ok,t72730_ok,t72731_ok,t72732_ok]
  decide +kernel
def t19508 : CertTree := (.branch false t39300 [(2,t39301),(3,t39302),(4,t39303),(5,t39304),(7,t39305)])
theorem t19508_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,2,0,6,7,3] [] [] t19508 = true := by
  dsimp only [t19508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39300_ok,t39301_ok,t39302_ok,t39303_ok,t39304_ok,t39305_ok]
  decide +kernel
def t19507 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t19507_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,2,7,6,0,3] [] [] t19507 = true := by
  decide +kernel
def t19506 : CertTree := (.branch false t39294 [(2,t39295),(3,t39296),(4,t39297),(7,t39298),(9,t39299)])
theorem t19506_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,2,0,6,0,3] [] [] t19506 = true := by
  dsimp only [t19506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39294_ok,t39295_ok,t39296_ok,t39297_ok,t39298_ok,t39299_ok]
  decide +kernel
def t19505 : CertTree := (.branch false t39288 [(2,t39289),(3,t39290),(5,t39291),(7,t39292),(9,t39293)])
theorem t19505_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,2,0,6,0,3] [] [] t19505 = true := by
  dsimp only [t19505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39288_ok,t39289_ok,t39290_ok,t39291_ok,t39292_ok,t39293_ok]
  decide +kernel
def t19504 : CertTree := (.branch false t39282 [(2,t39283),(4,t39284),(5,t39285),(7,t39286),(9,t39287)])
theorem t19504_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,2,0,6,0,3] [] [] t19504 = true := by
  dsimp only [t19504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39282_ok,t39283_ok,t39284_ok,t39285_ok,t39286_ok,t39287_ok]
  decide +kernel
def t19503 : CertTree := (.dual 5 [(1,p 0x2e5a924c941c89e58841842082102)] [])
theorem t19503_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,2,0,6,0,3] [] [] t19503 = true := by
  decide +kernel
def t19502 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t19502_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,2,0,6,0,3] [7] [] t19502 = true := by
  decide +kernel
def t19501 : CertTree := (.advance 5 7 t39281)
theorem t19501_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,2,0,0,7,3] [] [] t19501 = true := by
  dsimp only [t19501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39281_ok]
  decide +kernel
def t19500 : CertTree := (.dual 5 [(1,p 0x2e5a924c941c420c3cd24418818c2),(1,p 0x5294)] [])
theorem t19500_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,2,0,7,0,3] [] [] t19500 = true := by
  decide +kernel
def t19499 : CertTree := (.dual 9996 [(370,p 0x2eb96940b49c5a4c4d134618830c2),(741,p 0x175ca4a04a4e3cd24418820c2),(370,p 0xba64a503491c318818c2)] [])
theorem t19499_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,2,7,0,0,3] [] [] t19499 = true := by
  decide +kernel
def t19498 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t19498_ok : checkTreeNode 12 85 8 [4,1,0,0,7,6,2,0,0,0,3] [] [] t19498 = true := by
  decide +kernel
def t19497 : CertTree := (.dual 10000 [(250,p 0x2ebae5a0e2d062641483c718830c2),(167,p 0x2ebae520e250622394824418820c2),(916,p 0x2eba64a0e21061e314824418820c2),(667,p 0x2a4a52)] [])
theorem t19497_ok : checkTreeNode 12 85 8 [4,1,0,7,0,6,2,0,0,0,3] [] [] t19497 = true := by
  decide +kernel
def t19496 : CertTree := (.conflictDup 1 3 5 7)
theorem t19496_ok : checkTreeNode 12 85 8 [4,1,7,0,0,6,2,0,0,0,3] [] [] t19496 = true := by
  decide +kernel
def t19495 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t19495_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,2,0,0,0,3] [7] [] t19495 = true := by
  decide +kernel
def t8958 : CertTree := (.branch false t19502 [(2,t19503),(3,t19504),(4,t19505),(5,t19506),(7,t19507),(9,t19508)])
theorem t8958_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,2,0,6,0,3] [] [] t8958 = true := by
  dsimp only [t8958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19502_ok,t19503_ok,t19504_ok,t19505_ok,t19506_ok,t19507_ok,t19508_ok]
  decide +kernel
def t8957 : CertTree := (.dual 10001 [(455,p 0x5d72d2816939544f34518828c2),(454,p 0x5d72d2816939344f2c518828c2),(455,p 0xb92948f2c91c318818c2)] [])
theorem t8957_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,2,6,0,0,3] [] [] t8957 = true := by
  decide +kernel
def t8956 : CertTree := (.branch false t19495 [(2,t19496),(3,t19497),(4,t19498),(7,t19499),(8,t19500),(9,t19501)])
theorem t8956_ok : checkTreeNode 12 85 7 [4,1,0,0,0,6,2,0,0,0,3] [] [] t8956 = true := by
  dsimp only [t8956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19495_ok,t19496_ok,t19497_ok,t19498_ok,t19499_ok,t19500_ok,t19501_ok]
  decide +kernel
end Pure12L85
