import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209107 : CertTree := (.conflictDup 1 3 6 8)
theorem t209107_ok : checkTreeNode 11 72 14 [1,11,9,0,2,4,13,7,3,5] [] [] t209107 = true := by
  decide +kernel
def t209106 : CertTree := (.conflictDup 3 5 7 10)
theorem t209106_ok : checkTreeNode 11 72 14 [1,11,9,13,2,4,0,7,3,5] [] [] t209106 = true := by
  decide +kernel
def t209105 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t209105_ok : checkTreeNode 11 72 14 [1,11,9,0,2,4,0,7,3,5] [13] [] t209105 = true := by
  decide +kernel
def t209104 : CertTree := (.conflictDup 0 3 6 9)
theorem t209104_ok : checkTreeNode 11 72 14 [1,11,9,0,2,4,13,5,3,7] [] [] t209104 = true := by
  decide +kernel
def t209103 : CertTree := (.conflictDup 3 5 7 10)
theorem t209103_ok : checkTreeNode 11 72 14 [1,11,9,13,2,4,0,5,3,7] [] [] t209103 = true := by
  decide +kernel
def t209102 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209102_ok : checkTreeNode 11 72 14 [1,11,9,0,2,4,0,5,3,7] [13] [] t209102 = true := by
  decide +kernel
def t186489 : CertTree := (.conflictDup 2 5 6 9)
theorem t186489_ok : checkTreeNode 11 72 13 [1,0,9,11,2,4,12,7,3,5] [] [] t186489 = true := by
  decide +kernel
def t186488 : CertTree := (.conflictDup 0 2 3 5)
theorem t186488_ok : checkTreeNode 11 72 13 [1,12,9,11,2,4,0,7,3,5] [] [] t186488 = true := by
  decide +kernel
def t186487 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t186487_ok : checkTreeNode 11 72 13 [1,0,9,11,2,4,0,7,3,5] [12] [] t186487 = true := by
  decide +kernel
def t186486 : CertTree := (.branch false t209105 [(3,t209106),(6,t209107)])
theorem t186486_ok : checkTreeNode 11 72 13 [1,11,9,0,2,4,0,7,3,5] [] [] t186486 = true := by
  dsimp only [t186486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209105_ok,t209106_ok,t209107_ok]
  decide +kernel
def t186485 : CertTree := (.conflictDup 4 7 7 9)
theorem t186485_ok : checkTreeNode 11 72 13 [1,10,7,0,2,4,9,12,3,5] [] [] t186485 = true := by
  decide +kernel
def t186484 : CertTree := (.conflictDup 0 3 3 6)
theorem t186484_ok : checkTreeNode 11 72 13 [1,10,7,12,2,4,9,0,3,5] [] [] t186484 = true := by
  decide +kernel
def t186483 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t186483_ok : checkTreeNode 11 72 13 [1,10,7,0,2,4,9,0,3,5] [12] [] t186483 = true := by
  decide +kernel
def t186482 : CertTree := (.conflictDup 1 3 5 7)
theorem t186482_ok : checkTreeNode 11 72 13 [1,9,7,0,2,4,12,11,3,5] [] [] t186482 = true := by
  decide +kernel
def t186481 : CertTree := (.conflictDup 2 4 7 10)
theorem t186481_ok : checkTreeNode 11 72 13 [1,9,7,12,2,4,0,11,3,5] [] [] t186481 = true := by
  decide +kernel
def t186480 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t186480_ok : checkTreeNode 11 72 13 [1,9,7,0,2,4,0,11,3,5] [12] [] t186480 = true := by
  decide +kernel
def t186479 : CertTree := (.branch false t209102 [(3,t209103),(6,t209104)])
theorem t186479_ok : checkTreeNode 11 72 13 [1,11,9,0,2,4,0,5,3,7] [] [] t186479 = true := by
  dsimp only [t186479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209102_ok,t209103_ok,t209104_ok]
  decide +kernel
def t186478 : CertTree := (.conflictDup 5 7 7 9)
theorem t186478_ok : checkTreeNode 11 72 13 [1,8,5,0,2,4,11,12,3,7] [] [] t186478 = true := by
  decide +kernel
def t186477 : CertTree := (.conflictDup 2 4 4 7)
theorem t186477_ok : checkTreeNode 11 72 13 [1,8,5,12,2,4,11,0,3,7] [] [] t186477 = true := by
  decide +kernel
def t186476 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t186476_ok : checkTreeNode 11 72 13 [1,8,5,0,2,4,11,0,3,7] [12] [] t186476 = true := by
  decide +kernel
def t155212 : CertTree := (.conflictDup 5 7 7 10)
theorem t155212_ok : checkTreeNode 11 72 12 [1,0,9,0,2,4,11,7,3,5] [] [] t155212 = true := by
  decide +kernel
def t155211 : CertTree := (.branch false t186487 [(1,t186488),(6,t186489)])
theorem t155211_ok : checkTreeNode 11 72 12 [1,0,9,11,2,4,0,7,3,5] [] [] t155211 = true := by
  dsimp only [t155211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186487_ok,t186488_ok,t186489_ok]
  decide +kernel
def t155210 : CertTree := (.advance 0 2 t186486)
theorem t155210_ok : checkTreeNode 11 72 12 [1,11,9,0,2,4,0,7,3,5] [] [] t155210 = true := by
  dsimp only [t155210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186486_ok]
  decide +kernel
def t155209 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t155209_ok : checkTreeNode 11 72 12 [1,0,9,0,2,4,0,7,3,5] [11] [] t155209 = true := by
  decide +kernel
def t155208 : CertTree := (.branch false t186483 [(3,t186484),(7,t186485)])
theorem t155208_ok : checkTreeNode 11 72 12 [1,10,7,0,2,4,9,0,3,5] [] [] t155208 = true := by
  dsimp only [t155208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186483_ok,t186484_ok,t186485_ok]
  decide +kernel
def t155207 : CertTree := (.branch false t186480 [(3,t186481),(6,t186482)])
theorem t155207_ok : checkTreeNode 11 72 12 [1,9,7,0,2,4,0,11,3,5] [] [] t155207 = true := by
  dsimp only [t155207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186480_ok,t186481_ok,t186482_ok]
  decide +kernel
def t155206 : CertTree := (.conflictDup 0 3 4 7)
theorem t155206_ok : checkTreeNode 11 72 12 [1,9,7,0,2,4,11,0,3,5] [] [] t155206 = true := by
  decide +kernel
def t155205 : CertTree := (.conflictDup 0 3 3 6)
theorem t155205_ok : checkTreeNode 11 72 12 [1,9,7,11,2,4,0,0,3,5] [] [] t155205 = true := by
  decide +kernel
def t155204 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t155204_ok : checkTreeNode 11 72 12 [1,9,7,0,2,4,0,0,3,5] [11] [] t155204 = true := by
  decide +kernel
def t155203 : CertTree := (.conflictDup 5 7 7 10)
theorem t155203_ok : checkTreeNode 11 72 12 [1,0,9,0,2,4,11,5,3,7] [] [] t155203 = true := by
  decide +kernel
def t155202 : CertTree := (.dual 10007 [(455,p 0xa94730a39449c81ce31a3082),(2727,p 0x1ce70a1082)] [])
theorem t155202_ok : checkTreeNode 11 72 12 [1,0,9,11,2,4,0,5,3,7] [] [] t155202 = true := by
  decide +kernel
def t155201 : CertTree := (.advance 0 2 t186479)
theorem t155201_ok : checkTreeNode 11 72 12 [1,11,9,0,2,4,0,5,3,7] [] [] t155201 = true := by
  dsimp only [t155201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186479_ok]
  decide +kernel
def t155200 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t155200_ok : checkTreeNode 11 72 12 [1,0,9,0,2,4,0,5,3,7] [11] [] t155200 = true := by
  decide +kernel
def t155199 : CertTree := (.conflictDup 0 3 7 9)
theorem t155199_ok : checkTreeNode 11 72 12 [1,8,5,0,2,4,0,11,3,7] [] [] t155199 = true := by
  decide +kernel
def t155198 : CertTree := (.branch false t186476 [(3,t186477),(7,t186478)])
theorem t155198_ok : checkTreeNode 11 72 12 [1,8,5,0,2,4,11,0,3,7] [] [] t155198 = true := by
  dsimp only [t155198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186476_ok,t186477_ok,t186478_ok]
  decide +kernel
def t155197 : CertTree := (.conflictDup 1 3 3 5)
theorem t155197_ok : checkTreeNode 11 72 12 [1,8,5,11,2,4,0,0,3,7] [] [] t155197 = true := by
  decide +kernel
def t155196 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t155196_ok : checkTreeNode 11 72 12 [1,8,5,0,2,4,0,0,3,7] [11] [] t155196 = true := by
  decide +kernel
def t117698 : CertTree := (.branch false t155209 [(1,t155210),(3,t155211),(6,t155212)])
theorem t117698_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,0,7,3,5] [] [] t117698 = true := by
  dsimp only [t117698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155209_ok,t155210_ok,t155211_ok,t155212_ok]
  decide +kernel
def t117697 : CertTree := (.conflictDup 4 7 7 9)
theorem t117697_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,7,10,3,5] [] [] t117697 = true := by
  decide +kernel
def t117696 : CertTree := (.dual 5003 [(278,p 0xa94838a418520a25041a3082),(1111,p 0x21080a1082)] [])
theorem t117696_ok : checkTreeNode 11 72 11 [1,0,9,10,2,4,7,0,3,5] [] [] t117696 = true := by
  decide +kernel
def t117695 : CertTree := (.conflictDup 0 2 5 7)
theorem t117695_ok : checkTreeNode 11 72 11 [1,10,9,0,2,4,7,0,3,5] [] [] t117695 = true := by
  decide +kernel
def t117694 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117694_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,7,0,3,5] [10] [] t117694 = true := by
  decide +kernel
def t117693 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(1666,p 0xa1082)] [])
theorem t117693_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,10,9,3,5] [] [] t117693 = true := by
  decide +kernel
def t117692 : CertTree := (.conflictDup 2 4 7 10)
theorem t117692_ok : checkTreeNode 11 72 11 [1,0,7,10,2,4,0,9,3,5] [] [] t117692 = true := by
  decide +kernel
def t117691 : CertTree := (.conflictDup 1 3 7 10)
theorem t117691_ok : checkTreeNode 11 72 11 [1,10,7,0,2,4,0,9,3,5] [] [] t117691 = true := by
  decide +kernel
def t117690 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117690_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,0,9,3,5] [10] [] t117690 = true := by
  decide +kernel
def t117689 : CertTree := (.conflictDup 5 7 7 9)
theorem t117689_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,9,10,3,5] [] [] t117689 = true := by
  decide +kernel
def t117688 : CertTree := (.dual 5003 [(278,p 0xa94838a418520a25041a3082),(1111,p 0x21080a1082)] [])
theorem t117688_ok : checkTreeNode 11 72 11 [1,0,7,10,2,4,9,0,3,5] [] [] t117688 = true := by
  decide +kernel
def t117687 : CertTree := (.advance 0 2 t155208)
theorem t117687_ok : checkTreeNode 11 72 11 [1,10,7,0,2,4,9,0,3,5] [] [] t117687 = true := by
  dsimp only [t117687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155208_ok]
  decide +kernel
def t117686 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117686_ok : checkTreeNode 11 72 11 [1,0,7,0,2,4,9,0,3,5] [10] [] t117686 = true := by
  decide +kernel
def t117685 : CertTree := (.branch false t155204 [(3,t155205),(6,t155206),(7,t155207)])
theorem t117685_ok : checkTreeNode 11 72 11 [1,9,7,0,2,4,0,0,3,5] [] [] t117685 = true := by
  dsimp only [t117685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155204_ok,t155205_ok,t155206_ok,t155207_ok]
  decide +kernel
def t117684 : CertTree := (.branch false t155200 [(1,t155201),(3,t155202),(6,t155203)])
theorem t117684_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,0,5,3,7] [] [] t117684 = true := by
  dsimp only [t117684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155200_ok,t155201_ok,t155202_ok,t155203_ok]
  decide +kernel
def t117683 : CertTree := (.branch false t155196 [(3,t155197),(6,t155198),(7,t155199)])
theorem t117683_ok : checkTreeNode 11 72 11 [1,8,5,0,2,4,0,0,3,7] [] [] t117683 = true := by
  dsimp only [t117683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155196_ok,t155197_ok,t155198_ok,t155199_ok]
  decide +kernel
def t79245 : CertTree := (.conflictDup 4 7 7 10)
theorem t79245_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,9,7,3,5] [] [] t79245 = true := by
  decide +kernel
def t79244 : CertTree := (.conflictDup 3 6 7 10)
theorem t79244_ok : checkTreeNode 11 72 10 [1,0,0,9,2,4,0,7,3,5] [] [] t79244 = true := by
  decide +kernel
def t79243 : CertTree := (.advance 7 9 t117698)
theorem t79243_ok : checkTreeNode 11 72 10 [1,0,9,0,2,4,0,7,3,5] [] [] t79243 = true := by
  dsimp only [t79243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117698_ok]
  decide +kernel
def t79242 : CertTree := (.conflictDup 0 2 7 9)
theorem t79242_ok : checkTreeNode 11 72 10 [1,9,0,0,2,4,0,7,3,5] [] [] t79242 = true := by
  decide +kernel
def t79241 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t79241_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,0,7,3,5] [9] [] t79241 = true := by
  decide +kernel
def t79240 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t79240_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,7,9,3,5] [] [] t79240 = true := by
  decide +kernel
def t79239 : CertTree := (.conflictDup 3 5 5 7)
theorem t79239_ok : checkTreeNode 11 72 10 [1,0,0,9,2,4,7,0,3,5] [] [] t79239 = true := by
  decide +kernel
def t79238 : CertTree := (.branch false t117694 [(1,t117695),(3,t117696),(7,t117697)])
theorem t79238_ok : checkTreeNode 11 72 10 [1,0,9,0,2,4,7,0,3,5] [] [] t79238 = true := by
  dsimp only [t79238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117694_ok,t117695_ok,t117696_ok,t117697_ok]
  decide +kernel
def t79237 : CertTree := (.dual 2 [(1,p 0x21081618c6),(1,p 0x842018c6)] [])
theorem t79237_ok : checkTreeNode 11 72 10 [1,9,0,0,2,4,7,0,3,5] [] [] t79237 = true := by
  decide +kernel
def t79236 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t79236_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,7,0,3,5] [9] [] t79236 = true := by
  decide +kernel
def t79235 : CertTree := (.branch false t117690 [(1,t117691),(3,t117692),(6,t117693)])
theorem t79235_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,0,9,3,5] [] [] t79235 = true := by
  dsimp only [t79235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117690_ok,t117691_ok,t117692_ok,t117693_ok]
  decide +kernel
def t79234 : CertTree := (.branch false t117686 [(1,t117687),(3,t117688),(7,t117689)])
theorem t79234_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,9,0,3,5] [] [] t79234 = true := by
  dsimp only [t79234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117686_ok,t117687_ok,t117688_ok,t117689_ok]
  decide +kernel
def t79233 : CertTree := (.dual 9998 [(333,p 0x2aa94730a39441c81ce31a3082),(1667,p 0xa9e39cc1ce50e1882)] [])
theorem t79233_ok : checkTreeNode 11 72 10 [1,0,7,9,2,4,0,0,3,5] [] [] t79233 = true := by
  decide +kernel
def t79232 : CertTree := (.advance 0 2 t117685)
theorem t79232_ok : checkTreeNode 11 72 10 [1,9,7,0,2,4,0,0,3,5] [] [] t79232 = true := by
  dsimp only [t79232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117685_ok]
  decide +kernel
def t79231 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79231_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,0,0,3,5] [9] [] t79231 = true := by
  decide +kernel
def t79230 : CertTree := (.conflictDup 4 7 7 10)
theorem t79230_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,9,5,3,7] [] [] t79230 = true := by
  decide +kernel
def t79229 : CertTree := (.conflictDup 3 6 7 10)
theorem t79229_ok : checkTreeNode 11 72 10 [1,0,0,9,2,4,0,5,3,7] [] [] t79229 = true := by
  decide +kernel
def t79228 : CertTree := (.advance 8 10 t117684)
theorem t79228_ok : checkTreeNode 11 72 10 [1,0,9,0,2,4,0,5,3,7] [] [] t79228 = true := by
  dsimp only [t79228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117684_ok]
  decide +kernel
def t79227 : CertTree := (.conflictDup 0 2 8 10)
theorem t79227_ok : checkTreeNode 11 72 10 [1,9,0,0,2,4,0,5,3,7] [] [] t79227 = true := by
  decide +kernel
def t79226 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t79226_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,0,5,3,7] [9] [] t79226 = true := by
  decide +kernel
def t79225 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t79225_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,9,8,3,7] [] [] t79225 = true := by
  decide +kernel
def t79224 : CertTree := (.conflictDup 3 5 7 9)
theorem t79224_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,0,8,3,7] [] [] t79224 = true := by
  decide +kernel
def t79223 : CertTree := (.conflictDup 0 2 8 10)
theorem t79223_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,0,8,3,7] [] [] t79223 = true := by
  decide +kernel
def t79222 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79222_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,0,8,3,7] [9] [] t79222 = true := by
  decide +kernel
def t79221 : CertTree := (.advance 8 10 t117683)
theorem t79221_ok : checkTreeNode 11 72 10 [1,8,5,0,2,4,0,0,3,7] [] [] t79221 = true := by
  dsimp only [t79221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117683_ok]
  decide +kernel
def t79220 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t79220_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,9,7,3,8] [] [] t79220 = true := by
  decide +kernel
def t79219 : CertTree := (.conflictDup 3 5 8 10)
theorem t79219_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,0,7,3,8] [] [] t79219 = true := by
  decide +kernel
def t79218 : CertTree := (.conflictDup 0 2 7 9)
theorem t79218_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,0,7,3,8] [] [] t79218 = true := by
  decide +kernel
def t79217 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79217_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,0,7,3,8] [9] [] t79217 = true := by
  decide +kernel
def t45832 : CertTree := (.branch false t79241 [(1,t79242),(2,t79243),(3,t79244),(6,t79245)])
theorem t45832_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,0,7,3,5] [] [] t45832 = true := by
  dsimp only [t45832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79241_ok,t79242_ok,t79243_ok,t79244_ok,t79245_ok]
  decide +kernel
def t45831 : CertTree := (.branch false t79236 [(1,t79237),(2,t79238),(3,t79239),(7,t79240)])
theorem t45831_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,7,0,3,5] [] [] t45831 = true := by
  dsimp only [t45831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79236_ok,t79237_ok,t79238_ok,t79239_ok,t79240_ok]
  decide +kernel
def t45830 : CertTree := (.branch false t79231 [(1,t79232),(3,t79233),(6,t79234),(7,t79235)])
theorem t45830_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,0,0,3,5] [] [] t45830 = true := by
  dsimp only [t45830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79231_ok,t79232_ok,t79233_ok,t79234_ok,t79235_ok]
  decide +kernel
def t45829 : CertTree := (.branch false t79226 [(1,t79227),(2,t79228),(3,t79229),(6,t79230)])
theorem t45829_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,0,5,3,7] [] [] t45829 = true := by
  dsimp only [t45829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79226_ok,t79227_ok,t79228_ok,t79229_ok,t79230_ok]
  decide +kernel
def t45828 : CertTree := (.branch false t79222 [(1,t79223),(3,t79224),(6,t79225)])
theorem t45828_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,8,3,7] [] [] t45828 = true := by
  dsimp only [t45828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79222_ok,t79223_ok,t79224_ok,t79225_ok]
  decide +kernel
def t45827 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t45827_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,8,0,3,7] [] [] t45827 = true := by
  decide +kernel
def t45826 : CertTree := (.conflictDup 3 5 8 10)
theorem t45826_ok : checkTreeNode 11 72 9 [1,0,5,8,2,4,0,0,3,7] [] [] t45826 = true := by
  decide +kernel
def t45825 : CertTree := (.advance 0 2 t79221)
theorem t45825_ok : checkTreeNode 11 72 9 [1,8,5,0,2,4,0,0,3,7] [] [] t45825 = true := by
  dsimp only [t45825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79221_ok]
  decide +kernel
def t45824 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45824_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,0,3,7] [8] [] t45824 = true := by
  decide +kernel
def t45823 : CertTree := (.branch false t79217 [(1,t79218),(3,t79219),(6,t79220)])
theorem t45823_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,7,3,8] [] [] t45823 = true := by
  dsimp only [t45823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79217_ok,t79218_ok,t79219_ok,t79220_ok]
  decide +kernel
def t45822 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t45822_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,8,7,3,0] [] [] t45822 = true := by
  decide +kernel
def t45821 : CertTree := (.conflictDup 3 5 7 9)
theorem t45821_ok : checkTreeNode 11 72 9 [1,0,5,8,2,4,0,7,3,0] [] [] t45821 = true := by
  decide +kernel
def t45820 : CertTree := (.dual 9996 [(714,p 0xa94a48a520a94730a39478e41862083102),(715,p 0x2a5292),(3571,p 0x5294)] [])
theorem t45820_ok : checkTreeNode 11 72 9 [1,8,5,0,2,4,0,7,3,0] [] [] t45820 = true := by
  decide +kernel
def t45819 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t45819_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,7,3,0] [8] [] t45819 = true := by
  decide +kernel
def t22729 : CertTree := (.advance 8 10 t45832)
theorem t22729_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,7,3,5] [] [] t22729 = true := by
  dsimp only [t22729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45832_ok]
  decide +kernel
def t22728 : CertTree := (.advance 8 10 t45831)
theorem t22728_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,7,0,3,5] [] [] t22728 = true := by
  dsimp only [t22728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45831_ok]
  decide +kernel
def t22727 : CertTree := (.dual 10004 [(417,p 0x55528e614728939079a3082),(416,p 0x2a78e730739468e1882),(834,p 0x4c739c38a1082),(1250,p 0x44739c38a1082)] [])
theorem t22727_ok : checkTreeNode 11 72 8 [1,0,0,7,2,4,0,0,3,5] [] [] t22727 = true := by
  decide +kernel
def t22726 : CertTree := (.advance 8 10 t45830)
theorem t22726_ok : checkTreeNode 11 72 8 [1,0,7,0,2,4,0,0,3,5] [] [] t22726 = true := by
  dsimp only [t22726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45830_ok]
  decide +kernel
def t22725 : CertTree := (.conflictDup 0 2 8 10)
theorem t22725_ok : checkTreeNode 11 72 8 [1,7,0,0,2,4,0,0,3,5] [] [] t22725 = true := by
  decide +kernel
def t22724 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t22724_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,0,3,5] [7] [] t22724 = true := by
  decide +kernel
def t22723 : CertTree := (.advance 7 9 t45829)
theorem t22723_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,5,3,7] [] [] t22723 = true := by
  dsimp only [t22723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45829_ok]
  decide +kernel
def t22722 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t22722_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,7,5,3,0] [] [] t22722 = true := by
  decide +kernel
def t22721 : CertTree := (.dual 10005 [(556,p 0x15294914a41528e614728739069a3082),(555,p 0xa94a48a52078e730739438e1882),(556,p 0x54a52452903c739838e1882),(3333,p 0x5294)] [])
theorem t22721_ok : checkTreeNode 11 72 8 [1,0,0,7,2,4,0,5,3,0] [] [] t22721 = true := by
  decide +kernel
def t22720 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t22720_ok : checkTreeNode 11 72 8 [1,0,7,0,2,4,0,5,3,0] [] [] t22720 = true := by
  decide +kernel
def t22719 : CertTree := (.conflictDup 0 2 7 9)
theorem t22719_ok : checkTreeNode 11 72 8 [1,7,0,0,2,4,0,5,3,0] [] [] t22719 = true := by
  decide +kernel
def t22718 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22718_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,5,3,0] [7] [] t22718 = true := by
  decide +kernel
def t22717 : CertTree := (.branch false t45824 [(1,t45825),(3,t45826),(6,t45827),(7,t45828)])
theorem t22717_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,0,3,7] [] [] t22717 = true := by
  dsimp only [t22717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45824_ok,t45825_ok,t45826_ok,t45827_ok,t45828_ok]
  decide +kernel
def t22716 : CertTree := (.branch false t45819 [(1,t45820),(3,t45821),(6,t45822),(9,t45823)])
theorem t22716_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,7,3,0] [] [] t22716 = true := by
  dsimp only [t22716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45819_ok,t45820_ok,t45821_ok,t45822_ok,t45823_ok]
  decide +kernel
def t22715 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t22715_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,7,0,3,0] [] [] t22715 = true := by
  decide +kernel
def t22714 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t22714_ok : checkTreeNode 11 72 8 [1,0,5,7,2,4,0,0,3,0] [] [] t22714 = true := by
  decide +kernel
def t22713 : CertTree := (.dual 9999 [(769,p 0x1529492aa92730939478c41862083102),(513,p 0xa94a4933c739839ca),(1282,p 0xa5284210),(4615,p 0x5294)] [])
theorem t22713_ok : checkTreeNode 11 72 8 [1,7,5,0,2,4,0,0,3,0] [] [] t22713 = true := by
  decide +kernel
def t22712 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22712_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,0,3,0] [7] [] t22712 = true := by
  decide +kernel
def t8720 : CertTree := (.branch false t22724 [(1,t22725),(2,t22726),(3,t22727),(6,t22728),(7,t22729)])
theorem t8720_ok : checkTreeNode 11 72 7 [1,0,0,0,2,4,0,0,3,5] [] [] t8720 = true := by
  dsimp only [t8720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22724_ok,t22725_ok,t22726_ok,t22727_ok,t22728_ok,t22729_ok]
  decide +kernel
def t8719 : CertTree := (.branch false t22718 [(1,t22719),(2,t22720),(3,t22721),(6,t22722),(9,t22723)])
theorem t8719_ok : checkTreeNode 11 72 7 [1,0,0,0,2,4,0,5,3,0] [] [] t8719 = true := by
  dsimp only [t8719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22718_ok,t22719_ok,t22720_ok,t22721_ok,t22722_ok,t22723_ok]
  decide +kernel
def t8718 : CertTree := (.branch false t22712 [(1,t22713),(3,t22714),(6,t22715),(7,t22716),(9,t22717)])
theorem t8718_ok : checkTreeNode 11 72 7 [1,0,5,0,2,4,0,0,3,0] [] [] t8718 = true := by
  dsimp only [t8718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22712_ok,t22713_ok,t22714_ok,t22715_ok,t22716_ok,t22717_ok]
  decide +kernel
def t2619 : CertTree := (.advance 4 6 t8720)
theorem t2619_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,0,3,5] [] [] t2619 = true := by
  dsimp only [t2619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8720_ok]
  decide +kernel
def t2618 : CertTree := (.advance 4 6 t8719)
theorem t2618_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,5,3,0] [] [] t2618 = true := by
  dsimp only [t2618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8719_ok]
  decide +kernel
def t2617 : CertTree := (.dual 10000 [(476,p 0x2a529254a41c520c29051e79a3082),(238,p 0x2a529254a41c4a0c25051e68e1882),(238,p 0x2a52924c941c420c21051a48e1882),(477,p 0x2a529221081238e1882),(238,p 0x2a529210840a1082),(476,p 0x1529490a1082),(3333,p 0x5294)] [])
theorem t2617_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,5,0,3,0] [] [] t2617 = true := by
  decide +kernel
def t2616 : CertTree := (.dual 10004 [(650,p 0x2a529255528e612728939069a3082),(73,p 0x2a529254f1ce60e728739069a3082),(606,p 0x2a52924c739c48a1082),(58,p 0xa94a48942048a1082),(607,p 0x1529490a1082)] [])
theorem t2616_ok : checkTreeNode 11 72 6 [1,0,0,5,2,4,0,0,3,0] [] [] t2616 = true := by
  decide +kernel
def t2615 : CertTree := (.advance 4 6 t8718)
theorem t2615_ok : checkTreeNode 11 72 6 [1,0,5,0,2,4,0,0,3,0] [] [] t2615 = true := by
  dsimp only [t2615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8718_ok]
  decide +kernel
def t2614 : CertTree := (.conflictDup 0 2 4 6)
theorem t2614_ok : checkTreeNode 11 72 6 [1,5,0,0,2,4,0,0,3,0] [] [] t2614 = true := by
  decide +kernel
def t2613 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t2613_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,0,3,0] [5] [] t2613 = true := by
  decide +kernel
def t550 : CertTree := (.branch false t2613 [(1,t2614),(2,t2615),(3,t2616),(6,t2617),(7,t2618),(9,t2619)])
theorem t550_ok : checkTreeNode 11 72 5 [1,0,0,0,2,4,0,0,3,0] [] [] t550 = true := by
  dsimp only [t550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2613_ok,t2614_ok,t2615_ok,t2616_ok,t2617_ok,t2618_ok,t2619_ok]
  decide +kernel
end Pure11L72
