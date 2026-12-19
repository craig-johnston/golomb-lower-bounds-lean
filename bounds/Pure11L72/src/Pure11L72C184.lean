import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229447 : CertTree := (.conflictDup 1 3 7 9)
theorem t229447_ok : checkTreeNode 11 72 17 [6,1,16,2,9,4,10,12,5,3] [] [] t229447 = true := by
  decide +kernel
def t229446 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229446_ok : checkTreeNode 11 72 17 [6,1,0,2,9,4,10,12,5,3] [16] [] t229446 = true := by
  decide +kernel
def t227563 : CertTree := (.branch false t229446 [(2,t229447)])
theorem t227563_ok : checkTreeNode 11 72 16 [6,1,0,2,9,4,10,12,5,3] [] [] t227563 = true := by
  dsimp only [t227563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229446_ok,t229447_ok]
  decide +kernel
def t224055 : CertTree := (.advance 3 6 t227563)
theorem t224055_ok : checkTreeNode 11 72 15 [6,1,0,2,9,4,10,12,5,3] [] [] t224055 = true := by
  dsimp only [t224055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227563_ok]
  decide +kernel
def t224054 : CertTree := (.conflictDup 4 7 7 9)
theorem t224054_ok : checkTreeNode 11 72 15 [5,1,0,2,9,4,8,14,7,3] [] [] t224054 = true := by
  decide +kernel
def t224053 : CertTree := (.conflictDup 1 3 3 6)
theorem t224053_ok : checkTreeNode 11 72 15 [5,1,14,2,9,4,8,0,7,3] [] [] t224053 = true := by
  decide +kernel
def t224052 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224052_ok : checkTreeNode 11 72 15 [5,1,0,2,9,4,8,0,7,3] [14] [] t224052 = true := by
  decide +kernel
def t215740 : CertTree := (.advance 5 7 t224055)
theorem t215740_ok : checkTreeNode 11 72 14 [6,1,0,2,9,4,10,12,5,3] [] [] t215740 = true := by
  dsimp only [t215740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224055_ok]
  decide +kernel
def t215739 : CertTree := (.branch false t224052 [(2,t224053),(7,t224054)])
theorem t215739_ok : checkTreeNode 11 72 14 [5,1,0,2,9,4,8,0,7,3] [] [] t215739 = true := by
  dsimp only [t215739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224052_ok,t224053_ok,t224054_ok]
  decide +kernel
def t199044 : CertTree := (.advance 4 6 t215740)
theorem t199044_ok : checkTreeNode 11 72 13 [6,1,0,2,9,4,10,12,5,3] [] [] t199044 = true := by
  dsimp only [t199044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215740_ok]
  decide +kernel
def t199043 : CertTree := (.conflictDup 2 4 5 7)
theorem t199043_ok : checkTreeNode 11 72 13 [6,1,12,2,9,4,10,0,5,3] [] [] t199043 = true := by
  decide +kernel
def t199042 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199042_ok : checkTreeNode 11 72 13 [6,1,0,2,9,4,10,0,5,3] [12] [] t199042 = true := by
  decide +kernel
def t199041 : CertTree := (.advance 4 6 t215739)
theorem t199041_ok : checkTreeNode 11 72 13 [5,1,0,2,9,4,8,0,7,3] [] [] t199041 = true := by
  dsimp only [t199041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215739_ok]
  decide +kernel
def t171694 : CertTree := (.conflictDup 4 6 7 9)
theorem t171694_ok : checkTreeNode 11 72 12 [6,1,0,2,11,4,9,10,5,3] [] [] t171694 = true := by
  decide +kernel
def t171693 : CertTree := (.conflictDup 0 3 7 10)
theorem t171693_ok : checkTreeNode 11 72 12 [6,1,11,2,0,4,9,10,5,3] [] [] t171693 = true := by
  decide +kernel
def t171692 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171692_ok : checkTreeNode 11 72 12 [6,1,0,2,0,4,9,10,5,3] [11] [] t171692 = true := by
  decide +kernel
def t171691 : CertTree := (.conflictDup 3 6 7 9)
theorem t171691_ok : checkTreeNode 11 72 12 [6,1,0,2,10,4,9,11,5,3] [] [] t171691 = true := by
  decide +kernel
def t171690 : CertTree := (.conflictDup 2 4 5 7)
theorem t171690_ok : checkTreeNode 11 72 12 [6,1,11,2,10,4,9,0,5,3] [] [] t171690 = true := by
  decide +kernel
def t171689 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171689_ok : checkTreeNode 11 72 12 [6,1,0,2,10,4,9,0,5,3] [11] [] t171689 = true := by
  decide +kernel
def t171688 : CertTree := (.branch false t199042 [(2,t199043),(7,t199044)])
theorem t171688_ok : checkTreeNode 11 72 12 [6,1,0,2,9,4,10,0,5,3] [] [] t171688 = true := by
  dsimp only [t171688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199042_ok,t199043_ok,t199044_ok]
  decide +kernel
def t171687 : CertTree := (.conflictDup 4 6 7 9)
theorem t171687_ok : checkTreeNode 11 72 12 [5,1,0,2,11,4,9,8,7,3] [] [] t171687 = true := by
  decide +kernel
def t171686 : CertTree := (.conflictDup 0 3 6 8)
theorem t171686_ok : checkTreeNode 11 72 12 [5,1,11,2,0,4,9,8,7,3] [] [] t171686 = true := by
  decide +kernel
def t171685 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171685_ok : checkTreeNode 11 72 12 [5,1,0,2,0,4,9,8,7,3] [11] [] t171685 = true := by
  decide +kernel
def t171684 : CertTree := (.conflictDup 3 6 6 8)
theorem t171684_ok : checkTreeNode 11 72 12 [5,1,0,2,11,4,8,9,7,3] [] [] t171684 = true := by
  decide +kernel
def t171683 : CertTree := (.conflictDup 0 4 7 10)
theorem t171683_ok : checkTreeNode 11 72 12 [5,1,11,2,0,4,8,9,7,3] [] [] t171683 = true := by
  decide +kernel
def t171682 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171682_ok : checkTreeNode 11 72 12 [5,1,0,2,0,4,8,9,7,3] [11] [] t171682 = true := by
  decide +kernel
def t171681 : CertTree := (.advance 5 7 t199041)
theorem t171681_ok : checkTreeNode 11 72 12 [5,1,0,2,9,4,8,0,7,3] [] [] t171681 = true := by
  dsimp only [t171681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199041_ok]
  decide +kernel
def t136256 : CertTree := (.conflictDup 5 7 7 9)
theorem t136256_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,10,9,5,3] [] [] t136256 = true := by
  decide +kernel
def t136255 : CertTree := (.conflictDup 4 6 7 9)
theorem t136255_ok : checkTreeNode 11 72 11 [6,1,0,2,10,4,0,9,5,3] [] [] t136255 = true := by
  decide +kernel
def t136254 : CertTree := (.conflictDup 0 3 7 10)
theorem t136254_ok : checkTreeNode 11 72 11 [6,1,10,2,0,4,0,9,5,3] [] [] t136254 = true := by
  decide +kernel
def t136253 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136253_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,0,9,5,3] [10] [] t136253 = true := by
  decide +kernel
def t136252 : CertTree := (.branch false t171692 [(2,t171693),(4,t171694)])
theorem t136252_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,9,10,5,3] [] [] t136252 = true := by
  dsimp only [t136252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171692_ok,t171693_ok,t171694_ok]
  decide +kernel
def t136251 : CertTree := (.branch false t171689 [(2,t171690),(7,t171691)])
theorem t136251_ok : checkTreeNode 11 72 11 [6,1,0,2,10,4,9,0,5,3] [] [] t136251 = true := by
  dsimp only [t136251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171689_ok,t171690_ok,t171691_ok]
  decide +kernel
def t136250 : CertTree := (.conflictDup 1 4 5 7)
theorem t136250_ok : checkTreeNode 11 72 11 [6,1,10,2,0,4,9,0,5,3] [] [] t136250 = true := by
  decide +kernel
def t136249 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136249_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,9,0,5,3] [10] [] t136249 = true := by
  decide +kernel
def t136248 : CertTree := (.conflictDup 3 6 7 9)
theorem t136248_ok : checkTreeNode 11 72 11 [6,1,0,2,9,4,0,10,5,3] [] [] t136248 = true := by
  decide +kernel
def t136247 : CertTree := (.advance 3 5 t171688)
theorem t136247_ok : checkTreeNode 11 72 11 [6,1,0,2,9,4,10,0,5,3] [] [] t136247 = true := by
  dsimp only [t136247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171688_ok]
  decide +kernel
def t136246 : CertTree := (.conflictDup 1 4 4 6)
theorem t136246_ok : checkTreeNode 11 72 11 [6,1,10,2,9,4,0,0,5,3] [] [] t136246 = true := by
  decide +kernel
def t136245 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136245_ok : checkTreeNode 11 72 11 [6,1,0,2,9,4,0,0,5,3] [10] [] t136245 = true := by
  decide +kernel
def t136244 : CertTree := (.conflictDup 5 7 7 10)
theorem t136244_ok : checkTreeNode 11 72 11 [7,1,0,2,0,4,10,5,6,3] [] [] t136244 = true := by
  decide +kernel
def t136243 : CertTree := (.conflictDup 4 6 7 10)
theorem t136243_ok : checkTreeNode 11 72 11 [7,1,0,2,10,4,0,5,6,3] [] [] t136243 = true := by
  decide +kernel
def t136242 : CertTree := (.conflictDup 1 3 7 9)
theorem t136242_ok : checkTreeNode 11 72 11 [7,1,10,2,0,4,0,5,6,3] [] [] t136242 = true := by
  decide +kernel
def t136241 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136241_ok : checkTreeNode 11 72 11 [7,1,0,2,0,4,0,5,6,3] [10] [] t136241 = true := by
  decide +kernel
def t136240 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t136240_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,5,10,8,3] [] [] t136240 = true := by
  decide +kernel
def t136239 : CertTree := (.dual 10002 [(617,p 0x15290714830a41452083c718830c2),(124,p 0x54941c420c34618828c2)] [])
theorem t136239_ok : checkTreeNode 11 72 11 [6,1,0,2,10,4,5,0,8,3] [] [] t136239 = true := by
  decide +kernel
def t136238 : CertTree := (.conflictDup 1 3 8 10)
theorem t136238_ok : checkTreeNode 11 72 11 [6,1,10,2,0,4,5,0,8,3] [] [] t136238 = true := by
  decide +kernel
def t136237 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136237_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,5,0,8,3] [10] [] t136237 = true := by
  decide +kernel
def t136236 : CertTree := (.branch false t171685 [(2,t171686),(4,t171687)])
theorem t136236_ok : checkTreeNode 11 72 11 [5,1,0,2,0,4,9,8,7,3] [] [] t136236 = true := by
  dsimp only [t136236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171685_ok,t171686_ok,t171687_ok]
  decide +kernel
def t136235 : CertTree := (.branch false t171682 [(2,t171683),(4,t171684)])
theorem t136235_ok : checkTreeNode 11 72 11 [5,1,0,2,0,4,8,9,7,3] [] [] t136235 = true := by
  dsimp only [t136235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171682_ok,t171683_ok,t171684_ok]
  decide +kernel
def t136234 : CertTree := (.advance 3 5 t171681)
theorem t136234_ok : checkTreeNode 11 72 11 [5,1,0,2,9,4,8,0,7,3] [] [] t136234 = true := by
  dsimp only [t136234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171681_ok]
  decide +kernel
def t136233 : CertTree := (.conflictDup 3 6 6 8)
theorem t136233_ok : checkTreeNode 11 72 11 [5,1,0,2,10,4,9,7,8,3] [] [] t136233 = true := by
  decide +kernel
def t136232 : CertTree := (.conflictDup 1 3 8 10)
theorem t136232_ok : checkTreeNode 11 72 11 [5,1,10,2,0,4,9,7,8,3] [] [] t136232 = true := by
  decide +kernel
def t136231 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136231_ok : checkTreeNode 11 72 11 [5,1,0,2,0,4,9,7,8,3] [10] [] t136231 = true := by
  decide +kernel
def t136230 : CertTree := (.conflictDup 3 5 8 10)
theorem t136230_ok : checkTreeNode 11 72 11 [5,1,0,2,10,4,7,8,9,3] [] [] t136230 = true := by
  decide +kernel
def t136229 : CertTree := (.conflictDup 2 4 8 10)
theorem t136229_ok : checkTreeNode 11 72 11 [5,1,10,2,0,4,7,8,9,3] [] [] t136229 = true := by
  decide +kernel
def t136228 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136228_ok : checkTreeNode 11 72 11 [5,1,0,2,0,4,7,8,9,3] [10] [] t136228 = true := by
  decide +kernel
def t97407 : CertTree := (.branch false t136253 [(2,t136254),(4,t136255),(6,t136256)])
theorem t97407_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,0,9,5,3] [] [] t97407 = true := by
  dsimp only [t97407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136253_ok,t136254_ok,t136255_ok,t136256_ok]
  decide +kernel
def t97406 : CertTree := (.branch false t136249 [(2,t136250),(4,t136251),(7,t136252)])
theorem t97406_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,9,0,5,3] [] [] t97406 = true := by
  dsimp only [t97406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136249_ok,t136250_ok,t136251_ok,t136252_ok]
  decide +kernel
def t97405 : CertTree := (.branch false t136245 [(2,t136246),(6,t136247),(7,t136248)])
theorem t97405_ok : checkTreeNode 11 72 10 [6,1,0,2,9,4,0,0,5,3] [] [] t97405 = true := by
  dsimp only [t97405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136245_ok,t136246_ok,t136247_ok,t136248_ok]
  decide +kernel
def t97404 : CertTree := (.dual 2 [(2,p 0x44739c294a)] [])
theorem t97404_ok : checkTreeNode 11 72 10 [6,1,9,2,0,4,0,0,5,3] [] [] t97404 = true := by
  decide +kernel
def t97403 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97403_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,0,0,5,3] [9] [] t97403 = true := by
  decide +kernel
def t97402 : CertTree := (.branch false t136241 [(2,t136242),(4,t136243),(6,t136244)])
theorem t97402_ok : checkTreeNode 11 72 10 [7,1,0,2,0,4,0,5,6,3] [] [] t97402 = true := by
  dsimp only [t97402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136241_ok,t136242_ok,t136243_ok,t136244_ok]
  decide +kernel
def t97401 : CertTree := (.conflictDup 5 7 7 9)
theorem t97401_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,9,5,8,3] [] [] t97401 = true := by
  decide +kernel
def t97400 : CertTree := (.conflictDup 3 5 8 10)
theorem t97400_ok : checkTreeNode 11 72 10 [6,1,0,2,9,4,0,5,8,3] [] [] t97400 = true := by
  decide +kernel
def t97399 : CertTree := (.conflictDup 2 4 8 10)
theorem t97399_ok : checkTreeNode 11 72 10 [6,1,9,2,0,4,0,5,8,3] [] [] t97399 = true := by
  decide +kernel
def t97398 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97398_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,0,5,8,3] [9] [] t97398 = true := by
  decide +kernel
def t97397 : CertTree := (.conflictDup 4 6 8 10)
theorem t97397_ok : checkTreeNode 11 72 10 [6,1,0,2,8,4,0,5,9,3] [] [] t97397 = true := by
  decide +kernel
def t97396 : CertTree := (.conflictDup 3 6 6 8)
theorem t97396_ok : checkTreeNode 11 72 10 [6,1,0,2,8,4,9,5,0,3] [] [] t97396 = true := by
  decide +kernel
def t97395 : CertTree := (.conflictDup 1 4 4 6)
theorem t97395_ok : checkTreeNode 11 72 10 [6,1,9,2,8,4,0,5,0,3] [] [] t97395 = true := by
  decide +kernel
def t97394 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97394_ok : checkTreeNode 11 72 10 [6,1,0,2,8,4,0,5,0,3] [9] [] t97394 = true := by
  decide +kernel
def t97393 : CertTree := (.branch false t136237 [(2,t136238),(4,t136239),(7,t136240)])
theorem t97393_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,5,0,8,3] [] [] t97393 = true := by
  dsimp only [t97393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136237_ok,t136238_ok,t136239_ok,t136240_ok]
  decide +kernel
def t97392 : CertTree := (.advance 8 10 t136236)
theorem t97392_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,9,8,7,3] [] [] t97392 = true := by
  dsimp only [t97392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136236_ok]
  decide +kernel
def t97391 : CertTree := (.conflictDup 3 6 7 9)
theorem t97391_ok : checkTreeNode 11 72 10 [5,1,0,2,9,4,0,8,7,3] [] [] t97391 = true := by
  decide +kernel
def t97390 : CertTree := (.conflictDup 1 3 8 10)
theorem t97390_ok : checkTreeNode 11 72 10 [5,1,9,2,0,4,0,8,7,3] [] [] t97390 = true := by
  decide +kernel
def t97389 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97389_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,0,8,7,3] [9] [] t97389 = true := by
  decide +kernel
def t97388 : CertTree := (.advance 8 10 t136235)
theorem t97388_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,8,9,7,3] [] [] t97388 = true := by
  dsimp only [t97388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136235_ok]
  decide +kernel
def t97387 : CertTree := (.advance 8 10 t136234)
theorem t97387_ok : checkTreeNode 11 72 10 [5,1,0,2,9,4,8,0,7,3] [] [] t97387 = true := by
  dsimp only [t97387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136234_ok]
  decide +kernel
def t97386 : CertTree := (.conflictDup 1 3 8 10)
theorem t97386_ok : checkTreeNode 11 72 10 [5,1,9,2,0,4,8,0,7,3] [] [] t97386 = true := by
  decide +kernel
def t97385 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97385_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,8,0,7,3] [9] [] t97385 = true := by
  decide +kernel
def t97384 : CertTree := (.branch false t136231 [(2,t136232),(4,t136233)])
theorem t97384_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,9,7,8,3] [] [] t97384 = true := by
  dsimp only [t97384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136231_ok,t136232_ok,t136233_ok]
  decide +kernel
def t97383 : CertTree := (.conflictDup 3 5 8 10)
theorem t97383_ok : checkTreeNode 11 72 10 [5,1,0,2,9,4,0,7,8,3] [] [] t97383 = true := by
  decide +kernel
def t97382 : CertTree := (.conflictDup 2 4 8 10)
theorem t97382_ok : checkTreeNode 11 72 10 [5,1,9,2,0,4,0,7,8,3] [] [] t97382 = true := by
  decide +kernel
def t97381 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97381_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,0,7,8,3] [9] [] t97381 = true := by
  decide +kernel
def t97380 : CertTree := (.conflictDup 5 7 8 10)
theorem t97380_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,8,7,9,3] [] [] t97380 = true := by
  decide +kernel
def t97379 : CertTree := (.conflictDup 3 6 6 8)
theorem t97379_ok : checkTreeNode 11 72 10 [5,1,0,2,9,4,8,7,0,3] [] [] t97379 = true := by
  decide +kernel
def t97378 : CertTree := (.conflictDup 0 3 6 8)
theorem t97378_ok : checkTreeNode 11 72 10 [5,1,9,2,0,4,8,7,0,3] [] [] t97378 = true := by
  decide +kernel
def t97377 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97377_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,8,7,0,3] [9] [] t97377 = true := by
  decide +kernel
def t97376 : CertTree := (.conflictDup 4 6 8 10)
theorem t97376_ok : checkTreeNode 11 72 10 [5,1,0,2,8,4,0,7,9,3] [] [] t97376 = true := by
  decide +kernel
def t97375 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t97375_ok : checkTreeNode 11 72 10 [5,1,0,2,8,4,9,7,0,3] [] [] t97375 = true := by
  decide +kernel
def t97374 : CertTree := (.conflictDup 1 4 4 6)
theorem t97374_ok : checkTreeNode 11 72 10 [5,1,9,2,8,4,0,7,0,3] [] [] t97374 = true := by
  decide +kernel
def t97373 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97373_ok : checkTreeNode 11 72 10 [5,1,0,2,8,4,0,7,0,3] [9] [] t97373 = true := by
  decide +kernel
def t97372 : CertTree := (.branch false t136228 [(2,t136229),(4,t136230)])
theorem t97372_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,7,8,9,3] [] [] t97372 = true := by
  dsimp only [t97372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136228_ok,t136229_ok,t136230_ok]
  decide +kernel
def t97371 : CertTree := (.conflictDup 3 6 6 8)
theorem t97371_ok : checkTreeNode 11 72 10 [5,1,0,2,9,4,7,8,0,3] [] [] t97371 = true := by
  decide +kernel
def t97370 : CertTree := (.conflictDup 0 3 6 8)
theorem t97370_ok : checkTreeNode 11 72 10 [5,1,9,2,0,4,7,8,0,3] [] [] t97370 = true := by
  decide +kernel
def t97369 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97369_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,7,8,0,3] [9] [] t97369 = true := by
  decide +kernel
def t59652 : CertTree := (.branch false t97403 [(2,t97404),(4,t97405),(6,t97406),(7,t97407)])
theorem t59652_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,0,0,5,3] [] [] t59652 = true := by
  dsimp only [t59652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97403_ok,t97404_ok,t97405_ok,t97406_ok,t97407_ok]
  decide +kernel
def t59651 : CertTree := (.advance 8 10 t97402)
theorem t59651_ok : checkTreeNode 11 72 9 [7,1,0,2,0,4,0,5,6,3] [] [] t59651 = true := by
  dsimp only [t59651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97402_ok]
  decide +kernel
def t59650 : CertTree := (.branch false t97398 [(2,t97399),(4,t97400),(6,t97401)])
theorem t59650_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,0,5,8,3] [] [] t59650 = true := by
  dsimp only [t59650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97398_ok,t97399_ok,t97400_ok,t97401_ok]
  decide +kernel
def t59649 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59649_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,8,5,0,3] [] [] t59649 = true := by
  decide +kernel
def t59648 : CertTree := (.branch false t97394 [(2,t97395),(6,t97396),(8,t97397)])
theorem t59648_ok : checkTreeNode 11 72 9 [6,1,0,2,8,4,0,5,0,3] [] [] t59648 = true := by
  dsimp only [t59648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97394_ok,t97395_ok,t97396_ok,t97397_ok]
  decide +kernel
def t59647 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59647_ok : checkTreeNode 11 72 9 [6,1,8,2,0,4,0,5,0,3] [] [] t59647 = true := by
  decide +kernel
def t59646 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59646_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,0,5,0,3] [8] [] t59646 = true := by
  decide +kernel
def t59645 : CertTree := (.advance 5 7 t97393)
theorem t59645_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,5,0,8,3] [] [] t59645 = true := by
  dsimp only [t59645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97393_ok]
  decide +kernel
def t59644 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59644_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,5,8,0,3] [] [] t59644 = true := by
  decide +kernel
def t59643 : CertTree := (.dual 9998 [(714,p 0x555290714830841442083c718830c2),(2143,p 0x2a4210)] [])
theorem t59643_ok : checkTreeNode 11 72 9 [6,1,0,2,8,4,5,0,0,3] [] [] t59643 = true := by
  decide +kernel
def t59642 : CertTree := (.conflictDup 1 3 5 7)
theorem t59642_ok : checkTreeNode 11 72 9 [6,1,8,2,0,4,5,0,0,3] [] [] t59642 = true := by
  decide +kernel
def t59641 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59641_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,5,0,0,3] [8] [] t59641 = true := by
  decide +kernel
def t59640 : CertTree := (.branch false t97389 [(2,t97390),(4,t97391),(6,t97392)])
theorem t59640_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,0,8,7,3] [] [] t59640 = true := by
  dsimp only [t59640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97389_ok,t97390_ok,t97391_ok,t97392_ok]
  decide +kernel
def t59639 : CertTree := (.branch false t97385 [(2,t97386),(4,t97387),(7,t97388)])
theorem t59639_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,8,0,7,3] [] [] t59639 = true := by
  dsimp only [t59639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97385_ok,t97386_ok,t97387_ok,t97388_ok]
  decide +kernel
def t59638 : CertTree := (.conflictDup 3 5 8 10)
theorem t59638_ok : checkTreeNode 11 72 9 [5,1,0,2,8,4,0,0,7,3] [] [] t59638 = true := by
  decide +kernel
def t59637 : CertTree := (.conflictDup 2 4 8 10)
theorem t59637_ok : checkTreeNode 11 72 9 [5,1,8,2,0,4,0,0,7,3] [] [] t59637 = true := by
  decide +kernel
def t59636 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59636_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,0,0,7,3] [8] [] t59636 = true := by
  decide +kernel
def t59635 : CertTree := (.branch false t97381 [(2,t97382),(4,t97383),(6,t97384)])
theorem t59635_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,0,7,8,3] [] [] t59635 = true := by
  dsimp only [t59635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97381_ok,t97382_ok,t97383_ok,t97384_ok]
  decide +kernel
def t59634 : CertTree := (.branch false t97377 [(2,t97378),(4,t97379),(8,t97380)])
theorem t59634_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,8,7,0,3] [] [] t59634 = true := by
  dsimp only [t59634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97377_ok,t97378_ok,t97379_ok,t97380_ok]
  decide +kernel
def t59633 : CertTree := (.branch false t97373 [(2,t97374),(6,t97375),(8,t97376)])
theorem t59633_ok : checkTreeNode 11 72 9 [5,1,0,2,8,4,0,7,0,3] [] [] t59633 = true := by
  dsimp only [t59633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97373_ok,t97374_ok,t97375_ok,t97376_ok]
  decide +kernel
def t59632 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59632_ok : checkTreeNode 11 72 9 [5,1,8,2,0,4,0,7,0,3] [] [] t59632 = true := by
  decide +kernel
def t59631 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59631_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,0,7,0,3] [8] [] t59631 = true := by
  decide +kernel
def t59630 : CertTree := (.conflictDup 5 7 8 10)
theorem t59630_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,7,0,8,3] [] [] t59630 = true := by
  decide +kernel
def t59629 : CertTree := (.branch false t97369 [(2,t97370),(4,t97371),(8,t97372)])
theorem t59629_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,7,8,0,3] [] [] t59629 = true := by
  dsimp only [t59629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97369_ok,t97370_ok,t97371_ok,t97372_ok]
  decide +kernel
def t59628 : CertTree := (.dual 9998 [(714,p 0x555290714830841442083c718830c2),(2143,p 0x2a4210)] [])
theorem t59628_ok : checkTreeNode 11 72 9 [5,1,0,2,8,4,7,0,0,3] [] [] t59628 = true := by
  decide +kernel
def t59627 : CertTree := (.conflictDup 1 4 5 7)
theorem t59627_ok : checkTreeNode 11 72 9 [5,1,8,2,0,4,7,0,0,3] [] [] t59627 = true := by
  decide +kernel
def t59626 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59626_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,7,0,0,3] [8] [] t59626 = true := by
  decide +kernel
def t59625 : CertTree := (.conflictDup 4 6 8 10)
theorem t59625_ok : checkTreeNode 11 72 9 [5,1,0,2,7,4,0,0,8,3] [] [] t59625 = true := by
  decide +kernel
def t59624 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t59624_ok : checkTreeNode 11 72 9 [5,1,0,2,7,4,0,8,0,3] [] [] t59624 = true := by
  decide +kernel
def t59623 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t59623_ok : checkTreeNode 11 72 9 [5,1,0,2,7,4,8,0,0,3] [] [] t59623 = true := by
  decide +kernel
def t59622 : CertTree := (.conflictDup 1 4 4 6)
theorem t59622_ok : checkTreeNode 11 72 9 [5,1,8,2,7,4,0,0,0,3] [] [] t59622 = true := by
  decide +kernel
def t59621 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t59621_ok : checkTreeNode 11 72 9 [5,1,0,2,7,4,0,0,0,3] [8] [] t59621 = true := by
  decide +kernel
def t30356 : CertTree := (.conflictDup 5 7 7 9)
theorem t30356_ok : checkTreeNode 11 72 8 [0,1,0,2,0,4,7,6,5,3] [] [] t30356 = true := by
  decide +kernel
def t30355 : CertTree := (.conflictDup 4 6 7 9)
theorem t30355_ok : checkTreeNode 11 72 8 [0,1,0,2,7,4,0,6,5,3] [] [] t30355 = true := by
  decide +kernel
def t30354 : CertTree := (.conflictDup 1 3 8 10)
theorem t30354_ok : checkTreeNode 11 72 8 [0,1,7,2,0,4,0,6,5,3] [] [] t30354 = true := by
  decide +kernel
def t30353 : CertTree := (.conflictDup 0 2 8 10)
theorem t30353_ok : checkTreeNode 11 72 8 [7,1,0,2,0,4,0,6,5,3] [] [] t30353 = true := by
  decide +kernel
def t30352 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30352_ok : checkTreeNode 11 72 8 [0,1,0,2,0,4,0,6,5,3] [7] [] t30352 = true := by
  decide +kernel
def t30351 : CertTree := (.advance 8 10 t59652)
theorem t30351_ok : checkTreeNode 11 72 8 [6,1,0,2,0,4,0,0,5,3] [] [] t30351 = true := by
  dsimp only [t30351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59652_ok]
  decide +kernel
def t30350 : CertTree := (.conflictDup 5 7 7 9)
theorem t30350_ok : checkTreeNode 11 72 8 [0,1,0,2,0,4,7,5,6,3] [] [] t30350 = true := by
  decide +kernel
def t30349 : CertTree := (.conflictDup 3 5 8 10)
theorem t30349_ok : checkTreeNode 11 72 8 [0,1,0,2,7,4,0,5,6,3] [] [] t30349 = true := by
  decide +kernel
def t30348 : CertTree := (.conflictDup 2 4 8 10)
theorem t30348_ok : checkTreeNode 11 72 8 [0,1,7,2,0,4,0,5,6,3] [] [] t30348 = true := by
  decide +kernel
def t30347 : CertTree := (.advance 0 2 t59651)
theorem t30347_ok : checkTreeNode 11 72 8 [7,1,0,2,0,4,0,5,6,3] [] [] t30347 = true := by
  dsimp only [t30347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59651_ok]
  decide +kernel
def t30346 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30346_ok : checkTreeNode 11 72 8 [0,1,0,2,0,4,0,5,6,3] [7] [] t30346 = true := by
  decide +kernel
def t30345 : CertTree := (.branch false t59646 [(2,t59647),(4,t59648),(6,t59649),(8,t59650)])
theorem t30345_ok : checkTreeNode 11 72 8 [6,1,0,2,0,4,0,5,0,3] [] [] t30345 = true := by
  dsimp only [t30345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59646_ok,t59647_ok,t59648_ok,t59649_ok,t59650_ok]
  decide +kernel
def t30344 : CertTree := (.branch false t59641 [(2,t59642),(4,t59643),(7,t59644),(8,t59645)])
theorem t30344_ok : checkTreeNode 11 72 8 [6,1,0,2,0,4,5,0,0,3] [] [] t30344 = true := by
  dsimp only [t30344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59641_ok,t59642_ok,t59643_ok,t59644_ok,t59645_ok]
  decide +kernel
def t30343 : CertTree := (.branch false t59636 [(2,t59637),(4,t59638),(6,t59639),(7,t59640)])
theorem t30343_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,0,0,7,3] [] [] t30343 = true := by
  dsimp only [t30343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59636_ok,t59637_ok,t59638_ok,t59639_ok,t59640_ok]
  decide +kernel
def t30342 : CertTree := (.branch false t59631 [(2,t59632),(4,t59633),(6,t59634),(8,t59635)])
theorem t30342_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,0,7,0,3] [] [] t30342 = true := by
  dsimp only [t30342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59631_ok,t59632_ok,t59633_ok,t59634_ok,t59635_ok]
  decide +kernel
def t30341 : CertTree := (.branch false t59626 [(2,t59627),(4,t59628),(7,t59629),(8,t59630)])
theorem t30341_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,7,0,0,3] [] [] t30341 = true := by
  dsimp only [t30341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59626_ok,t59627_ok,t59628_ok,t59629_ok,t59630_ok]
  decide +kernel
def t30340 : CertTree := (.branch false t59621 [(2,t59622),(6,t59623),(7,t59624),(8,t59625)])
theorem t30340_ok : checkTreeNode 11 72 8 [5,1,0,2,7,4,0,0,0,3] [] [] t30340 = true := by
  dsimp only [t30340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59621_ok,t59622_ok,t59623_ok,t59624_ok,t59625_ok]
  decide +kernel
def t30339 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t30339_ok : checkTreeNode 11 72 8 [5,1,7,2,0,4,0,0,0,3] [] [] t30339 = true := by
  decide +kernel
def t30338 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30338_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,0,0,0,3] [7] [] t30338 = true := by
  decide +kernel
def t12511 : CertTree := (.branch false t30352 [(0,t30353),(2,t30354),(4,t30355),(6,t30356)])
theorem t12511_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,0,6,5,3] [] [] t12511 = true := by
  dsimp only [t12511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30352_ok,t30353_ok,t30354_ok,t30355_ok,t30356_ok]
  decide +kernel
def t12510 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12510_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,6,0,5,3] [] [] t12510 = true := by
  decide +kernel
def t12509 : CertTree := (.conflictDup 3 5 8 10)
theorem t12509_ok : checkTreeNode 11 72 7 [0,1,0,2,6,4,0,0,5,3] [] [] t12509 = true := by
  decide +kernel
def t12508 : CertTree := (.conflictDup 2 4 8 10)
theorem t12508_ok : checkTreeNode 11 72 7 [0,1,6,2,0,4,0,0,5,3] [] [] t12508 = true := by
  decide +kernel
def t12507 : CertTree := (.advance 0 2 t30351)
theorem t12507_ok : checkTreeNode 11 72 7 [6,1,0,2,0,4,0,0,5,3] [] [] t12507 = true := by
  dsimp only [t12507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30351_ok]
  decide +kernel
def t12506 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12506_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,0,0,5,3] [6] [] t12506 = true := by
  decide +kernel
def t12505 : CertTree := (.branch false t30346 [(0,t30347),(2,t30348),(4,t30349),(6,t30350)])
theorem t12505_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,0,5,6,3] [] [] t12505 = true := by
  dsimp only [t12505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30346_ok,t30347_ok,t30348_ok,t30349_ok,t30350_ok]
  decide +kernel
def t12504 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12504_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,6,5,0,3] [] [] t12504 = true := by
  decide +kernel
def t12503 : CertTree := (.dual 10002 [(370,p 0xa94941524e610728839068c310d),(618,p 0xa94941520e60e728739058a310b),(308,p 0x1525280e7385),(679,p 0x29290e7385),(62,p 0x149485),(1296,p 0x129485)] [])
theorem t12503_ok : checkTreeNode 11 72 7 [0,1,0,2,6,4,0,5,0,3] [] [] t12503 = true := by
  decide +kernel
def t12502 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12502_ok : checkTreeNode 11 72 7 [0,1,6,2,0,4,0,5,0,3] [] [] t12502 = true := by
  decide +kernel
def t12501 : CertTree := (.advance 0 2 t30345)
theorem t12501_ok : checkTreeNode 11 72 7 [6,1,0,2,0,4,0,5,0,3] [] [] t12501 = true := by
  dsimp only [t12501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30345_ok]
  decide +kernel
def t12500 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12500_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,0,5,0,3] [6] [] t12500 = true := by
  decide +kernel
def t12499 : CertTree := (.conflictDup 5 7 8 10)
theorem t12499_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,5,0,6,3] [] [] t12499 = true := by
  decide +kernel
def t12498 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t12498_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,5,6,0,3] [] [] t12498 = true := by
  decide +kernel
def t12497 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t12497_ok : checkTreeNode 11 72 7 [0,1,0,2,6,4,5,0,0,3] [] [] t12497 = true := by
  decide +kernel
def t12496 : CertTree := (.conflictDup 1 4 5 7)
theorem t12496_ok : checkTreeNode 11 72 7 [0,1,6,2,0,4,5,0,0,3] [] [] t12496 = true := by
  decide +kernel
def t12495 : CertTree := (.advance 0 2 t30344)
theorem t12495_ok : checkTreeNode 11 72 7 [6,1,0,2,0,4,5,0,0,3] [] [] t12495 = true := by
  dsimp only [t12495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30344_ok]
  decide +kernel
def t12494 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t12494_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,5,0,0,3] [6] [] t12494 = true := by
  decide +kernel
def t12493 : CertTree := (.branch false t30338 [(2,t30339),(4,t30340),(6,t30341),(7,t30342),(8,t30343)])
theorem t12493_ok : checkTreeNode 11 72 7 [5,1,0,2,0,4,0,0,0,3] [] [] t12493 = true := by
  dsimp only [t12493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30338_ok,t30339_ok,t30340_ok,t30341_ok,t30342_ok,t30343_ok]
  decide +kernel
def t3925 : CertTree := (.branch false t12506 [(0,t12507),(2,t12508),(4,t12509),(6,t12510),(7,t12511)])
theorem t3925_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,0,0,5,3] [] [] t3925 = true := by
  dsimp only [t3925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12506_ok,t12507_ok,t12508_ok,t12509_ok,t12510_ok,t12511_ok]
  decide +kernel
def t3924 : CertTree := (.branch false t12500 [(0,t12501),(2,t12502),(4,t12503),(6,t12504),(8,t12505)])
theorem t3924_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,0,5,0,3] [] [] t3924 = true := by
  dsimp only [t3924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12500_ok,t12501_ok,t12502_ok,t12503_ok,t12504_ok,t12505_ok]
  decide +kernel
def t3923 : CertTree := (.branch false t12494 [(0,t12495),(2,t12496),(4,t12497),(7,t12498),(8,t12499)])
theorem t3923_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,5,0,0,3] [] [] t3923 = true := by
  dsimp only [t3923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12494_ok,t12495_ok,t12496_ok,t12497_ok,t12498_ok,t12499_ok]
  decide +kernel
def t3922 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t3922_ok : checkTreeNode 11 72 6 [0,1,0,2,5,4,0,0,0,3] [] [] t3922 = true := by
  decide +kernel
def t3921 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t3921_ok : checkTreeNode 11 72 6 [0,1,5,2,0,4,0,0,0,3] [] [] t3921 = true := by
  decide +kernel
def t3920 : CertTree := (.advance 0 2 t12493)
theorem t3920_ok : checkTreeNode 11 72 6 [5,1,0,2,0,4,0,0,0,3] [] [] t3920 = true := by
  dsimp only [t3920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12493_ok]
  decide +kernel
def t3919 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t3919_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,0,0,0,3] [5] [] t3919 = true := by
  decide +kernel
def t893 : CertTree := (.branch false t3919 [(0,t3920),(2,t3921),(4,t3922),(6,t3923),(7,t3924),(8,t3925)])
theorem t893_ok : checkTreeNode 11 72 5 [0,1,0,2,0,4,0,0,0,3] [] [] t893 = true := by
  dsimp only [t893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3919_ok,t3920_ok,t3921_ok,t3922_ok,t3923_ok,t3924_ok,t3925_ok]
  decide +kernel
end Pure11L72
