import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229803 : CertTree := (.conflictDup 1 6 6 10)
theorem t229803_ok : checkTreeNode 11 72 17 [3,7,12,8,1,5,16,4,11,2] [] [] t229803 = true := by
  decide +kernel
def t229802 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229802_ok : checkTreeNode 11 72 17 [3,7,12,8,1,5,0,4,11,2] [16] [] t229802 = true := by
  decide +kernel
def t228405 : CertTree := (.branch false t229802 [(6,t229803)])
theorem t228405_ok : checkTreeNode 11 72 16 [3,7,12,8,1,5,0,4,11,2] [] [] t228405 = true := by
  dsimp only [t228405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229802_ok,t229803_ok]
  decide +kernel
def t228404 : CertTree := (.conflictDup 1 5 6 10)
theorem t228404_ok : checkTreeNode 11 72 16 [3,5,15,6,1,10,9,4,12,2] [] [] t228404 = true := by
  decide +kernel
def t228403 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228403_ok : checkTreeNode 11 72 16 [3,5,0,6,1,10,9,4,12,2] [15] [] t228403 = true := by
  decide +kernel
def t225667 : CertTree := (.advance 7 9 t228405)
theorem t225667_ok : checkTreeNode 11 72 15 [3,7,12,8,1,5,0,4,11,2] [] [] t225667 = true := by
  dsimp only [t225667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228405_ok]
  decide +kernel
def t225666 : CertTree := (.conflictDup 4 6 7 10)
theorem t225666_ok : checkTreeNode 11 72 15 [3,7,0,5,1,14,8,4,9,2] [] [] t225666 = true := by
  decide +kernel
def t225665 : CertTree := (.conflictDup 1 3 6 9)
theorem t225665_ok : checkTreeNode 11 72 15 [3,7,14,5,1,0,8,4,9,2] [] [] t225665 = true := by
  decide +kernel
def t225664 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225664_ok : checkTreeNode 11 72 15 [3,7,0,5,1,0,8,4,9,2] [14] [] t225664 = true := by
  decide +kernel
def t225663 : CertTree := (.branch false t228403 [(2,t228404)])
theorem t225663_ok : checkTreeNode 11 72 15 [3,5,0,6,1,10,9,4,12,2] [] [] t225663 = true := by
  dsimp only [t225663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228403_ok,t228404_ok]
  decide +kernel
def t219997 : CertTree := (.conflictDup 4 6 7 9)
theorem t219997_ok : checkTreeNode 11 72 14 [3,8,0,6,1,13,5,4,10,2] [] [] t219997 = true := by
  decide +kernel
def t219996 : CertTree := (.conflictDup 1 3 6 10)
theorem t219996_ok : checkTreeNode 11 72 14 [3,8,13,6,1,0,5,4,10,2] [] [] t219996 = true := by
  decide +kernel
def t219995 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219995_ok : checkTreeNode 11 72 14 [3,8,0,6,1,0,5,4,10,2] [13] [] t219995 = true := by
  decide +kernel
def t219994 : CertTree := (.advance 3 6 t225667)
theorem t219994_ok : checkTreeNode 11 72 14 [3,7,12,8,1,5,0,4,11,2] [] [] t219994 = true := by
  dsimp only [t219994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225667_ok]
  decide +kernel
def t219993 : CertTree := (.branch false t225664 [(2,t225665),(5,t225666)])
theorem t219993_ok : checkTreeNode 11 72 14 [3,7,0,5,1,0,8,4,9,2] [] [] t219993 = true := by
  dsimp only [t219993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225664_ok,t225665_ok,t225666_ok]
  decide +kernel
def t219992 : CertTree := (.advance 8 10 t225663)
theorem t219992_ok : checkTreeNode 11 72 14 [3,5,0,6,1,10,9,4,12,2] [] [] t219992 = true := by
  dsimp only [t219992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225663_ok]
  decide +kernel
def t207126 : CertTree := (.branch false t219995 [(2,t219996),(5,t219997)])
theorem t207126_ok : checkTreeNode 11 72 13 [3,8,0,6,1,0,5,4,10,2] [] [] t207126 = true := by
  dsimp only [t207126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219995_ok,t219996_ok,t219997_ok]
  decide +kernel
def t207125 : CertTree := (.conflictDup 5 7 7 10)
theorem t207125_ok : checkTreeNode 11 72 13 [3,7,0,8,1,5,12,4,11,2] [] [] t207125 = true := by
  decide +kernel
def t207124 : CertTree := (.advance 8 10 t219994)
theorem t207124_ok : checkTreeNode 11 72 13 [3,7,12,8,1,5,0,4,11,2] [] [] t207124 = true := by
  dsimp only [t207124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219994_ok]
  decide +kernel
def t207123 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t207123_ok : checkTreeNode 11 72 13 [3,7,0,8,1,5,0,4,11,2] [12] [] t207123 = true := by
  decide +kernel
def t207122 : CertTree := (.advance 7 9 t219993)
theorem t207122_ok : checkTreeNode 11 72 13 [3,7,0,5,1,0,8,4,9,2] [] [] t207122 = true := by
  dsimp only [t207122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219993_ok]
  decide +kernel
def t207121 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t207121_ok : checkTreeNode 11 72 13 [3,7,0,5,1,8,12,4,11,2] [] [] t207121 = true := by
  decide +kernel
def t207120 : CertTree := (.conflictDup 2 4 7 10)
theorem t207120_ok : checkTreeNode 11 72 13 [3,7,12,5,1,8,0,4,11,2] [] [] t207120 = true := by
  decide +kernel
def t207119 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t207119_ok : checkTreeNode 11 72 13 [3,7,0,5,1,8,0,4,11,2] [12] [] t207119 = true := by
  decide +kernel
def t207118 : CertTree := (.conflictDup 3 6 6 8)
theorem t207118_ok : checkTreeNode 11 72 13 [3,5,0,9,1,6,12,4,11,2] [] [] t207118 = true := by
  decide +kernel
def t207117 : CertTree := (.conflictDup 1 3 7 10)
theorem t207117_ok : checkTreeNode 11 72 13 [3,5,12,9,1,6,0,4,11,2] [] [] t207117 = true := by
  decide +kernel
def t207116 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t207116_ok : checkTreeNode 11 72 13 [3,5,0,9,1,6,0,4,11,2] [12] [] t207116 = true := by
  decide +kernel
def t207115 : CertTree := (.conflictDup 4 6 7 9)
theorem t207115_ok : checkTreeNode 11 72 13 [3,5,0,6,1,12,10,4,9,2] [] [] t207115 = true := by
  decide +kernel
def t207114 : CertTree := (.conflictDup 1 4 6 9)
theorem t207114_ok : checkTreeNode 11 72 13 [3,5,12,6,1,0,10,4,9,2] [] [] t207114 = true := by
  decide +kernel
def t207113 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t207113_ok : checkTreeNode 11 72 13 [3,5,0,6,1,0,10,4,9,2] [12] [] t207113 = true := by
  decide +kernel
def t207112 : CertTree := (.advance 6 8 t219992)
theorem t207112_ok : checkTreeNode 11 72 13 [3,5,0,6,1,10,9,4,12,2] [] [] t207112 = true := by
  dsimp only [t207112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219992_ok]
  decide +kernel
def t207111 : CertTree := (.conflictDup 1 4 5 8)
theorem t207111_ok : checkTreeNode 11 72 13 [3,5,12,6,1,10,9,4,0,2] [] [] t207111 = true := by
  decide +kernel
def t207110 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t207110_ok : checkTreeNode 11 72 13 [3,5,0,6,1,10,9,4,0,2] [12] [] t207110 = true := by
  decide +kernel
def t207109 : CertTree := (.conflictDup 3 6 6 8)
theorem t207109_ok : checkTreeNode 11 72 13 [3,5,0,6,1,9,12,4,11,2] [] [] t207109 = true := by
  decide +kernel
def t207108 : CertTree := (.conflictDup 1 3 7 10)
theorem t207108_ok : checkTreeNode 11 72 13 [3,5,12,6,1,9,0,4,11,2] [] [] t207108 = true := by
  decide +kernel
def t207107 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t207107_ok : checkTreeNode 11 72 13 [3,5,0,6,1,9,0,4,11,2] [12] [] t207107 = true := by
  decide +kernel
def t207106 : CertTree := (.conflictDup 3 6 7 9)
theorem t207106_ok : checkTreeNode 11 72 13 [3,5,0,6,1,9,11,4,12,2] [] [] t207106 = true := by
  decide +kernel
def t207105 : CertTree := (.conflictDup 1 5 5 8)
theorem t207105_ok : checkTreeNode 11 72 13 [3,5,12,6,1,9,11,4,0,2] [] [] t207105 = true := by
  decide +kernel
def t207104 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t207104_ok : checkTreeNode 11 72 13 [3,5,0,6,1,9,11,4,0,2] [12] [] t207104 = true := by
  decide +kernel
def t182612 : CertTree := (.conflictDup 4 6 7 9)
theorem t182612_ok : checkTreeNode 11 72 12 [3,0,0,6,1,11,5,4,8,2] [] [] t182612 = true := by
  decide +kernel
def t182611 : CertTree := (.conflictDup 2 4 6 9)
theorem t182611_ok : checkTreeNode 11 72 12 [3,0,11,6,1,0,5,4,8,2] [] [] t182611 = true := by
  decide +kernel
def t182610 : CertTree := (.conflictDup 0 2 7 10)
theorem t182610_ok : checkTreeNode 11 72 12 [3,11,0,6,1,0,5,4,8,2] [] [] t182610 = true := by
  decide +kernel
def t182609 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t182609_ok : checkTreeNode 11 72 12 [3,0,0,6,1,0,5,4,8,2] [11] [] t182609 = true := by
  decide +kernel
def t182608 : CertTree := (.advance 8 10 t207126)
theorem t182608_ok : checkTreeNode 11 72 12 [3,8,0,6,1,0,5,4,10,2] [] [] t182608 = true := by
  dsimp only [t182608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207126_ok]
  decide +kernel
def t182607 : CertTree := (.branch false t207123 [(2,t207124),(6,t207125)])
theorem t182607_ok : checkTreeNode 11 72 12 [3,7,0,8,1,5,0,4,11,2] [] [] t182607 = true := by
  dsimp only [t182607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207123_ok,t207124_ok,t207125_ok]
  decide +kernel
def t182606 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t182606_ok : checkTreeNode 11 72 12 [3,7,0,8,1,5,11,4,0,2] [] [] t182606 = true := by
  decide +kernel
def t182605 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c8)] [])
theorem t182605_ok : checkTreeNode 11 72 12 [3,7,11,8,1,5,0,4,0,2] [] [] t182605 = true := by
  decide +kernel
def t182604 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t182604_ok : checkTreeNode 11 72 12 [3,7,0,8,1,5,0,4,0,2] [11] [] t182604 = true := by
  decide +kernel
def t182603 : CertTree := (.advance 6 8 t207122)
theorem t182603_ok : checkTreeNode 11 72 12 [3,7,0,5,1,0,8,4,9,2] [] [] t182603 = true := by
  dsimp only [t182603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207122_ok]
  decide +kernel
def t182602 : CertTree := (.branch false t207119 [(2,t207120),(6,t207121)])
theorem t182602_ok : checkTreeNode 11 72 12 [3,7,0,5,1,8,0,4,11,2] [] [] t182602 = true := by
  dsimp only [t182602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207119_ok,t207120_ok,t207121_ok]
  decide +kernel
def t182601 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t182601_ok : checkTreeNode 11 72 12 [3,7,0,5,1,8,11,4,0,2] [] [] t182601 = true := by
  decide +kernel
def t182600 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t182600_ok : checkTreeNode 11 72 12 [3,7,11,5,1,8,0,4,0,2] [] [] t182600 = true := by
  decide +kernel
def t182599 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t182599_ok : checkTreeNode 11 72 12 [3,7,0,5,1,8,0,4,0,2] [11] [] t182599 = true := by
  decide +kernel
def t182598 : CertTree := (.branch false t207116 [(2,t207117),(6,t207118)])
theorem t182598_ok : checkTreeNode 11 72 12 [3,5,0,9,1,6,0,4,11,2] [] [] t182598 = true := by
  dsimp only [t182598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207116_ok,t207117_ok,t207118_ok]
  decide +kernel
def t182597 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t182597_ok : checkTreeNode 11 72 12 [3,5,0,9,1,6,11,4,0,2] [] [] t182597 = true := by
  decide +kernel
def t182596 : CertTree := (.conflictDup 1 3 3 6)
theorem t182596_ok : checkTreeNode 11 72 12 [3,5,11,9,1,6,0,4,0,2] [] [] t182596 = true := by
  decide +kernel
def t182595 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t182595_ok : checkTreeNode 11 72 12 [3,5,0,9,1,6,0,4,0,2] [11] [] t182595 = true := by
  decide +kernel
def t182594 : CertTree := (.branch false t207113 [(2,t207114),(5,t207115)])
theorem t182594_ok : checkTreeNode 11 72 12 [3,5,0,6,1,0,10,4,9,2] [] [] t182594 = true := by
  dsimp only [t182594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207113_ok,t207114_ok,t207115_ok]
  decide +kernel
def t182593 : CertTree := (.conflictDup 4 6 8 10)
theorem t182593_ok : checkTreeNode 11 72 12 [3,5,0,6,1,11,9,4,10,2] [] [] t182593 = true := by
  decide +kernel
def t182592 : CertTree := (.conflictDup 1 3 7 10)
theorem t182592_ok : checkTreeNode 11 72 12 [3,5,11,6,1,0,9,4,10,2] [] [] t182592 = true := by
  decide +kernel
def t182591 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182591_ok : checkTreeNode 11 72 12 [3,5,0,6,1,0,9,4,10,2] [11] [] t182591 = true := by
  decide +kernel
def t182590 : CertTree := (.branch false t207110 [(2,t207111),(8,t207112)])
theorem t182590_ok : checkTreeNode 11 72 12 [3,5,0,6,1,10,9,4,0,2] [] [] t182590 = true := by
  dsimp only [t182590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207110_ok,t207111_ok,t207112_ok]
  decide +kernel
def t182589 : CertTree := (.branch false t207107 [(2,t207108),(6,t207109)])
theorem t182589_ok : checkTreeNode 11 72 12 [3,5,0,6,1,9,0,4,11,2] [] [] t182589 = true := by
  dsimp only [t182589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207107_ok,t207108_ok,t207109_ok]
  decide +kernel
def t182588 : CertTree := (.branch false t207104 [(2,t207105),(8,t207106)])
theorem t182588_ok : checkTreeNode 11 72 12 [3,5,0,6,1,9,11,4,0,2] [] [] t182588 = true := by
  dsimp only [t182588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207104_ok,t207105_ok,t207106_ok]
  decide +kernel
def t182587 : CertTree := (.conflictDup 1 3 3 6)
theorem t182587_ok : checkTreeNode 11 72 12 [3,5,11,6,1,9,0,4,0,2] [] [] t182587 = true := by
  decide +kernel
def t182586 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t182586_ok : checkTreeNode 11 72 12 [3,5,0,6,1,9,0,4,0,2] [11] [] t182586 = true := by
  decide +kernel
def t149593 : CertTree := (.branch false t182609 [(1,t182610),(2,t182611),(5,t182612)])
theorem t149593_ok : checkTreeNode 11 72 11 [3,0,0,6,1,0,5,4,8,2] [] [] t149593 = true := by
  dsimp only [t149593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182609_ok,t182610_ok,t182611_ok,t182612_ok]
  decide +kernel
def t149592 : CertTree := (.advance 0 2 t182608)
theorem t149592_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,5,4,10,2] [] [] t149592 = true := by
  dsimp only [t149592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182608_ok]
  decide +kernel
def t149591 : CertTree := (.conflictDup 0 2 4 6)
theorem t149591_ok : checkTreeNode 11 72 11 [3,8,0,6,1,10,5,4,0,2] [] [] t149591 = true := by
  decide +kernel
def t149590 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t149590_ok : checkTreeNode 11 72 11 [3,8,10,6,1,0,5,4,0,2] [] [] t149590 = true := by
  decide +kernel
def t149589 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149589_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,5,4,0,2] [10] [] t149589 = true := by
  decide +kernel
def t149588 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t149588_ok : checkTreeNode 11 72 11 [3,0,8,0,1,5,10,4,7,2] [] [] t149588 = true := by
  decide +kernel
def t149587 : CertTree := (.conflictDup 3 5 7 9)
theorem t149587_ok : checkTreeNode 11 72 11 [3,0,8,10,1,5,0,4,7,2] [] [] t149587 = true := by
  decide +kernel
def t149586 : CertTree := (.conflictDup 0 2 7 10)
theorem t149586_ok : checkTreeNode 11 72 11 [3,10,8,0,1,5,0,4,7,2] [] [] t149586 = true := by
  decide +kernel
def t149585 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149585_ok : checkTreeNode 11 72 11 [3,0,8,0,1,5,0,4,7,2] [10] [] t149585 = true := by
  decide +kernel
def t149584 : CertTree := (.branch false t182604 [(2,t182605),(6,t182606),(8,t182607)])
theorem t149584_ok : checkTreeNode 11 72 11 [3,7,0,8,1,5,0,4,0,2] [] [] t149584 = true := by
  dsimp only [t149584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182604_ok,t182605_ok,t182606_ok,t182607_ok]
  decide +kernel
def t149583 : CertTree := (.conflictDup 4 6 7 9)
theorem t149583_ok : checkTreeNode 11 72 11 [3,0,0,5,1,10,8,4,7,2] [] [] t149583 = true := by
  decide +kernel
def t149582 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t149582_ok : checkTreeNode 11 72 11 [3,0,10,5,1,0,8,4,7,2] [] [] t149582 = true := by
  decide +kernel
def t149581 : CertTree := (.conflictDup 0 2 7 10)
theorem t149581_ok : checkTreeNode 11 72 11 [3,10,0,5,1,0,8,4,7,2] [] [] t149581 = true := by
  decide +kernel
def t149580 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149580_ok : checkTreeNode 11 72 11 [3,0,0,5,1,0,8,4,7,2] [10] [] t149580 = true := by
  decide +kernel
def t149579 : CertTree := (.conflictDup 0 2 8 10)
theorem t149579_ok : checkTreeNode 11 72 11 [3,9,0,5,1,7,0,4,10,2] [] [] t149579 = true := by
  decide +kernel
def t149578 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t149578_ok : checkTreeNode 11 72 11 [3,9,0,5,1,7,10,4,0,2] [] [] t149578 = true := by
  decide +kernel
def t149577 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t149577_ok : checkTreeNode 11 72 11 [3,9,10,5,1,7,0,4,0,2] [] [] t149577 = true := by
  decide +kernel
def t149576 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t149576_ok : checkTreeNode 11 72 11 [3,9,0,5,1,7,0,4,0,2] [10] [] t149576 = true := by
  decide +kernel
def t149575 : CertTree := (.advance 8 10 t182603)
theorem t149575_ok : checkTreeNode 11 72 11 [3,7,0,5,1,0,8,4,9,2] [] [] t149575 = true := by
  dsimp only [t149575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182603_ok]
  decide +kernel
def t149574 : CertTree := (.branch false t182599 [(2,t182600),(6,t182601),(8,t182602)])
theorem t149574_ok : checkTreeNode 11 72 11 [3,7,0,5,1,8,0,4,0,2] [] [] t149574 = true := by
  dsimp only [t149574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182599_ok,t182600_ok,t182601_ok,t182602_ok]
  decide +kernel
def t149573 : CertTree := (.conflictDup 0 3 7 9)
theorem t149573_ok : checkTreeNode 11 72 11 [3,6,5,0,1,7,0,4,10,2] [] [] t149573 = true := by
  decide +kernel
def t149572 : CertTree := (.conflictDup 0 3 6 8)
theorem t149572_ok : checkTreeNode 11 72 11 [3,6,5,0,1,7,10,4,0,2] [] [] t149572 = true := by
  decide +kernel
def t149571 : CertTree := (.conflictDup 1 3 3 5)
theorem t149571_ok : checkTreeNode 11 72 11 [3,6,5,10,1,7,0,4,0,2] [] [] t149571 = true := by
  decide +kernel
def t149570 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t149570_ok : checkTreeNode 11 72 11 [3,6,5,0,1,7,0,4,0,2] [10] [] t149570 = true := by
  decide +kernel
def t149569 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t149569_ok : checkTreeNode 11 72 11 [3,5,0,0,1,6,10,4,9,2] [] [] t149569 = true := by
  decide +kernel
def t149568 : CertTree := (.conflictDup 3 5 8 10)
theorem t149568_ok : checkTreeNode 11 72 11 [3,5,0,10,1,6,0,4,9,2] [] [] t149568 = true := by
  decide +kernel
def t149567 : CertTree := (.conflictDup 1 3 7 10)
theorem t149567_ok : checkTreeNode 11 72 11 [3,5,10,0,1,6,0,4,9,2] [] [] t149567 = true := by
  decide +kernel
def t149566 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t149566_ok : checkTreeNode 11 72 11 [3,5,0,0,1,6,0,4,9,2] [10] [] t149566 = true := by
  decide +kernel
def t149565 : CertTree := (.branch false t182595 [(2,t182596),(6,t182597),(8,t182598)])
theorem t149565_ok : checkTreeNode 11 72 11 [3,5,0,9,1,6,0,4,0,2] [] [] t149565 = true := by
  dsimp only [t149565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182595_ok,t182596_ok,t182597_ok,t182598_ok]
  decide +kernel
def t149564 : CertTree := (.conflictDup 1 3 7 9)
theorem t149564_ok : checkTreeNode 11 72 11 [3,5,9,0,1,6,0,4,10,2] [] [] t149564 = true := by
  decide +kernel
def t149563 : CertTree := (.conflictDup 1 3 6 8)
theorem t149563_ok : checkTreeNode 11 72 11 [3,5,9,0,1,6,10,4,0,2] [] [] t149563 = true := by
  decide +kernel
def t149562 : CertTree := (.conflictDup 0 3 3 6)
theorem t149562_ok : checkTreeNode 11 72 11 [3,5,9,10,1,6,0,4,0,2] [] [] t149562 = true := by
  decide +kernel
def t149561 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t149561_ok : checkTreeNode 11 72 11 [3,5,9,0,1,6,0,4,0,2] [10] [] t149561 = true := by
  decide +kernel
def t149560 : CertTree := (.advance 8 10 t182594)
theorem t149560_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,10,4,9,2] [] [] t149560 = true := by
  dsimp only [t149560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182594_ok]
  decide +kernel
def t149559 : CertTree := (.conflictDup 4 6 8 10)
theorem t149559_ok : checkTreeNode 11 72 11 [3,5,0,6,1,10,0,4,9,2] [] [] t149559 = true := by
  decide +kernel
def t149558 : CertTree := (.conflictDup 1 3 7 10)
theorem t149558_ok : checkTreeNode 11 72 11 [3,5,10,6,1,0,0,4,9,2] [] [] t149558 = true := by
  decide +kernel
def t149557 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t149557_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,0,4,9,2] [10] [] t149557 = true := by
  decide +kernel
def t149556 : CertTree := (.branch false t182591 [(2,t182592),(5,t182593)])
theorem t149556_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,9,4,10,2] [] [] t149556 = true := by
  dsimp only [t149556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182591_ok,t182592_ok,t182593_ok]
  decide +kernel
def t149555 : CertTree := (.advance 4 6 t182590)
theorem t149555_ok : checkTreeNode 11 72 11 [3,5,0,6,1,10,9,4,0,2] [] [] t149555 = true := by
  dsimp only [t149555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182590_ok]
  decide +kernel
def t149554 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t149554_ok : checkTreeNode 11 72 11 [3,5,10,6,1,0,9,4,0,2] [] [] t149554 = true := by
  decide +kernel
def t149553 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149553_ok : checkTreeNode 11 72 11 [3,5,0,6,1,0,9,4,0,2] [10] [] t149553 = true := by
  decide +kernel
def t149552 : CertTree := (.branch false t182586 [(2,t182587),(6,t182588),(8,t182589)])
theorem t149552_ok : checkTreeNode 11 72 11 [3,5,0,6,1,9,0,4,0,2] [] [] t149552 = true := by
  dsimp only [t149552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182586_ok,t182587_ok,t182588_ok,t182589_ok]
  decide +kernel
def t110406 : CertTree := (.advance 8 10 t149593)
theorem t110406_ok : checkTreeNode 11 72 10 [3,0,0,6,1,0,5,4,8,2] [] [] t110406 = true := by
  dsimp only [t110406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149593_ok]
  decide +kernel
def t110405 : CertTree := (.branch false t149589 [(2,t149590),(5,t149591),(8,t149592)])
theorem t110405_ok : checkTreeNode 11 72 10 [3,8,0,6,1,0,5,4,0,2] [] [] t110405 = true := by
  dsimp only [t110405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149589_ok,t149590_ok,t149591_ok,t149592_ok]
  decide +kernel
def t110404 : CertTree := (.branch false t149585 [(1,t149586),(3,t149587),(6,t149588)])
theorem t110404_ok : checkTreeNode 11 72 10 [3,0,8,0,1,5,0,4,7,2] [] [] t110404 = true := by
  dsimp only [t110404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149585_ok,t149586_ok,t149587_ok,t149588_ok]
  decide +kernel
def t110403 : CertTree := (.conflictDup 5 7 7 10)
theorem t110403_ok : checkTreeNode 11 72 10 [3,0,7,0,1,5,9,4,8,2] [] [] t110403 = true := by
  decide +kernel
def t110402 : CertTree := (.conflictDup 3 5 8 10)
theorem t110402_ok : checkTreeNode 11 72 10 [3,0,7,9,1,5,0,4,8,2] [] [] t110402 = true := by
  decide +kernel
def t110401 : CertTree := (.conflictDup 0 2 7 9)
theorem t110401_ok : checkTreeNode 11 72 10 [3,9,7,0,1,5,0,4,8,2] [] [] t110401 = true := by
  decide +kernel
def t110400 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110400_ok : checkTreeNode 11 72 10 [3,0,7,0,1,5,0,4,8,2] [9] [] t110400 = true := by
  decide +kernel
def t110399 : CertTree := (.conflictDup 0 2 8 10)
theorem t110399_ok : checkTreeNode 11 72 10 [3,8,7,0,1,5,0,4,9,2] [] [] t110399 = true := by
  decide +kernel
def t110398 : CertTree := (.conflictDup 0 3 5 8)
theorem t110398_ok : checkTreeNode 11 72 10 [3,8,7,0,1,5,9,4,0,2] [] [] t110398 = true := by
  decide +kernel
def t110397 : CertTree := (.conflictDup 1 3 3 6)
theorem t110397_ok : checkTreeNode 11 72 10 [3,8,7,9,1,5,0,4,0,2] [] [] t110397 = true := by
  decide +kernel
def t110396 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110396_ok : checkTreeNode 11 72 10 [3,8,7,0,1,5,0,4,0,2] [9] [] t110396 = true := by
  decide +kernel
def t110395 : CertTree := (.advance 0 2 t149584)
theorem t110395_ok : checkTreeNode 11 72 10 [3,7,0,8,1,5,0,4,0,2] [] [] t110395 = true := by
  dsimp only [t110395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149584_ok]
  decide +kernel
def t110394 : CertTree := (.conflictDup 1 3 7 10)
theorem t110394_ok : checkTreeNode 11 72 10 [3,7,8,0,1,5,0,4,9,2] [] [] t110394 = true := by
  decide +kernel
def t110393 : CertTree := (.conflictDup 0 3 5 8)
theorem t110393_ok : checkTreeNode 11 72 10 [3,7,8,0,1,5,9,4,0,2] [] [] t110393 = true := by
  decide +kernel
def t110392 : CertTree := (.conflictDup 1 3 3 6)
theorem t110392_ok : checkTreeNode 11 72 10 [3,7,8,9,1,5,0,4,0,2] [] [] t110392 = true := by
  decide +kernel
def t110391 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110391_ok : checkTreeNode 11 72 10 [3,7,8,0,1,5,0,4,0,2] [9] [] t110391 = true := by
  decide +kernel
def t110390 : CertTree := (.branch false t149580 [(1,t149581),(2,t149582),(5,t149583)])
theorem t110390_ok : checkTreeNode 11 72 10 [3,0,0,5,1,0,8,4,7,2] [] [] t110390 = true := by
  dsimp only [t110390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149580_ok,t149581_ok,t149582_ok,t149583_ok]
  decide +kernel
def t110389 : CertTree := (.conflictDup 4 6 8 10)
theorem t110389_ok : checkTreeNode 11 72 10 [3,0,0,5,1,9,7,4,8,2] [] [] t110389 = true := by
  decide +kernel
def t110388 : CertTree := (.conflictDup 2 4 7 10)
theorem t110388_ok : checkTreeNode 11 72 10 [3,0,9,5,1,0,7,4,8,2] [] [] t110388 = true := by
  decide +kernel
def t110387 : CertTree := (.conflictDup 0 2 7 9)
theorem t110387_ok : checkTreeNode 11 72 10 [3,9,0,5,1,0,7,4,8,2] [] [] t110387 = true := by
  decide +kernel
def t110386 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t110386_ok : checkTreeNode 11 72 10 [3,0,0,5,1,0,7,4,8,2] [9] [] t110386 = true := by
  decide +kernel
def t110385 : CertTree := (.conflictDup 3 6 7 9)
theorem t110385_ok : checkTreeNode 11 72 10 [3,0,0,5,1,7,0,4,9,2] [] [] t110385 = true := by
  decide +kernel
def t110384 : CertTree := (.conflictDup 3 6 6 8)
theorem t110384_ok : checkTreeNode 11 72 10 [3,0,0,5,1,7,9,4,0,2] [] [] t110384 = true := by
  decide +kernel
def t110383 : CertTree := (.dual 10000 [(385,p 0x54a4a0a92730939441c81ce31a3082),(384,p 0x2a525054839841ca20e41a3082),(1154,p 0x2a52501ce70a1082)] [])
theorem t110383_ok : checkTreeNode 11 72 10 [3,0,9,5,1,7,0,4,0,2] [] [] t110383 = true := by
  decide +kernel
def t110382 : CertTree := (.branch false t149576 [(2,t149577),(6,t149578),(8,t149579)])
theorem t110382_ok : checkTreeNode 11 72 10 [3,9,0,5,1,7,0,4,0,2] [] [] t110382 = true := by
  dsimp only [t110382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149576_ok,t149577_ok,t149578_ok,t149579_ok]
  decide +kernel
def t110381 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t110381_ok : checkTreeNode 11 72 10 [3,0,0,5,1,7,0,4,0,2] [9] [] t110381 = true := by
  decide +kernel
def t110380 : CertTree := (.advance 0 2 t149575)
theorem t110380_ok : checkTreeNode 11 72 10 [3,7,0,5,1,0,8,4,9,2] [] [] t110380 = true := by
  dsimp only [t110380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149575_ok]
  decide +kernel
def t110379 : CertTree := (.conflictDup 0 2 4 6)
theorem t110379_ok : checkTreeNode 11 72 10 [3,7,0,5,1,9,8,4,0,2] [] [] t110379 = true := by
  decide +kernel
def t110378 : CertTree := (.dual 10002 [(556,p 0xa94940a49c88e62863103186),(555,p 0x54a4a0524e4473143188),(556,p 0x2a52503c73143188)] [])
theorem t110378_ok : checkTreeNode 11 72 10 [3,7,9,5,1,0,8,4,0,2] [] [] t110378 = true := by
  decide +kernel
def t110377 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110377_ok : checkTreeNode 11 72 10 [3,7,0,5,1,0,8,4,0,2] [9] [] t110377 = true := by
  decide +kernel
def t110376 : CertTree := (.advance 0 2 t149574)
theorem t110376_ok : checkTreeNode 11 72 10 [3,7,0,5,1,8,0,4,0,2] [] [] t110376 = true := by
  dsimp only [t110376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149574_ok]
  decide +kernel
def t110375 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t110375_ok : checkTreeNode 11 72 10 [3,0,5,0,1,6,9,4,8,2] [] [] t110375 = true := by
  decide +kernel
def t110374 : CertTree := (.conflictDup 3 5 8 10)
theorem t110374_ok : checkTreeNode 11 72 10 [3,0,5,9,1,6,0,4,8,2] [] [] t110374 = true := by
  decide +kernel
def t110373 : CertTree := (.conflictDup 1 3 7 10)
theorem t110373_ok : checkTreeNode 11 72 10 [3,9,5,0,1,6,0,4,8,2] [] [] t110373 = true := by
  decide +kernel
def t110372 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110372_ok : checkTreeNode 11 72 10 [3,0,5,0,1,6,0,4,8,2] [9] [] t110372 = true := by
  decide +kernel
def t110371 : CertTree := (.conflictDup 0 2 8 10)
theorem t110371_ok : checkTreeNode 11 72 10 [3,8,5,0,1,6,0,4,9,2] [] [] t110371 = true := by
  decide +kernel
def t110370 : CertTree := (.conflictDup 1 3 6 8)
theorem t110370_ok : checkTreeNode 11 72 10 [3,8,5,0,1,6,9,4,0,2] [] [] t110370 = true := by
  decide +kernel
def t110369 : CertTree := (.conflictDup 0 3 3 6)
theorem t110369_ok : checkTreeNode 11 72 10 [3,8,5,9,1,6,0,4,0,2] [] [] t110369 = true := by
  decide +kernel
def t110368 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110368_ok : checkTreeNode 11 72 10 [3,8,5,0,1,6,0,4,0,2] [9] [] t110368 = true := by
  decide +kernel
def t110367 : CertTree := (.branch false t149570 [(3,t149571),(6,t149572),(8,t149573)])
theorem t110367_ok : checkTreeNode 11 72 10 [3,6,5,0,1,7,0,4,0,2] [] [] t110367 = true := by
  dsimp only [t110367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149570_ok,t149571_ok,t149572_ok,t149573_ok]
  decide +kernel
def t110366 : CertTree := (.conflictDup 0 3 7 10)
theorem t110366_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,6,4,9,2] [] [] t110366 = true := by
  decide +kernel
def t110365 : CertTree := (.conflictDup 4 6 6 8)
theorem t110365_ok : checkTreeNode 11 72 10 [3,5,7,0,1,9,6,4,0,2] [] [] t110365 = true := by
  decide +kernel
def t110364 : CertTree := (.conflictDup 3 5 6 8)
theorem t110364_ok : checkTreeNode 11 72 10 [3,5,7,9,1,0,6,4,0,2] [] [] t110364 = true := by
  decide +kernel
def t110363 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t110363_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,6,4,0,2] [9] [] t110363 = true := by
  decide +kernel
def t110362 : CertTree := (.branch false t149566 [(2,t149567),(3,t149568),(6,t149569)])
theorem t110362_ok : checkTreeNode 11 72 10 [3,5,0,0,1,6,0,4,9,2] [] [] t110362 = true := by
  dsimp only [t110362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149566_ok,t149567_ok,t149568_ok,t149569_ok]
  decide +kernel
def t110361 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t110361_ok : checkTreeNode 11 72 10 [3,5,0,0,1,6,9,4,0,2] [] [] t110361 = true := by
  decide +kernel
def t110360 : CertTree := (.advance 3 5 t149565)
theorem t110360_ok : checkTreeNode 11 72 10 [3,5,0,9,1,6,0,4,0,2] [] [] t110360 = true := by
  dsimp only [t110360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149565_ok]
  decide +kernel
def t110359 : CertTree := (.branch false t149561 [(3,t149562),(6,t149563),(8,t149564)])
theorem t110359_ok : checkTreeNode 11 72 10 [3,5,9,0,1,6,0,4,0,2] [] [] t110359 = true := by
  dsimp only [t110359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149561_ok,t149562_ok,t149563_ok,t149564_ok]
  decide +kernel
def t110358 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t110358_ok : checkTreeNode 11 72 10 [3,5,0,0,1,6,0,4,0,2] [9] [] t110358 = true := by
  decide +kernel
def t110357 : CertTree := (.branch false t149557 [(2,t149558),(5,t149559),(6,t149560)])
theorem t110357_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,0,4,9,2] [] [] t110357 = true := by
  dsimp only [t110357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149557_ok,t149558_ok,t149559_ok,t149560_ok]
  decide +kernel
def t110356 : CertTree := (.branch false t149553 [(2,t149554),(5,t149555),(8,t149556)])
theorem t110356_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,9,4,0,2] [] [] t110356 = true := by
  dsimp only [t110356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149553_ok,t149554_ok,t149555_ok,t149556_ok]
  decide +kernel
def t110355 : CertTree := (.advance 4 6 t149552)
theorem t110355_ok : checkTreeNode 11 72 10 [3,5,0,6,1,9,0,4,0,2] [] [] t110355 = true := by
  dsimp only [t110355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149552_ok]
  decide +kernel
def t110354 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t110354_ok : checkTreeNode 11 72 10 [3,5,9,6,1,0,0,4,0,2] [] [] t110354 = true := by
  decide +kernel
def t110353 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t110353_ok : checkTreeNode 11 72 10 [3,5,0,6,1,0,0,4,0,2] [9] [] t110353 = true := by
  decide +kernel
def t70724 : CertTree := (.advance 6 8 t110406)
theorem t70724_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,5,4,8,2] [] [] t70724 = true := by
  dsimp only [t70724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110406_ok]
  decide +kernel
def t70723 : CertTree := (.conflictDup 4 6 6 8)
theorem t70723_ok : checkTreeNode 11 72 9 [3,0,0,6,1,8,5,4,0,2] [] [] t70723 = true := by
  decide +kernel
def t70722 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t70722_ok : checkTreeNode 11 72 9 [3,0,8,6,1,0,5,4,0,2] [] [] t70722 = true := by
  decide +kernel
def t70721 : CertTree := (.advance 6 8 t110405)
theorem t70721_ok : checkTreeNode 11 72 9 [3,8,0,6,1,0,5,4,0,2] [] [] t70721 = true := by
  dsimp only [t70721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110405_ok]
  decide +kernel
def t70720 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t70720_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,5,4,0,2] [8] [] t70720 = true := by
  decide +kernel
def t70719 : CertTree := (.conflictDup 0 2 8 10)
theorem t70719_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,5,4,8,2] [] [] t70719 = true := by
  decide +kernel
def t70718 : CertTree := (.conflictDup 4 6 6 8)
theorem t70718_ok : checkTreeNode 11 72 9 [3,7,6,0,1,8,5,4,0,2] [] [] t70718 = true := by
  decide +kernel
def t70717 : CertTree := (.conflictDup 3 5 6 8)
theorem t70717_ok : checkTreeNode 11 72 9 [3,7,6,8,1,0,5,4,0,2] [] [] t70717 = true := by
  decide +kernel
def t70716 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t70716_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,5,4,0,2] [8] [] t70716 = true := by
  decide +kernel
def t70715 : CertTree := (.conflictDup 5 7 7 10)
theorem t70715_ok : checkTreeNode 11 72 9 [3,0,0,0,1,5,8,4,7,2] [] [] t70715 = true := by
  decide +kernel
def t70714 : CertTree := (.conflictDup 3 5 8 10)
theorem t70714_ok : checkTreeNode 11 72 9 [3,0,0,8,1,5,0,4,7,2] [] [] t70714 = true := by
  decide +kernel
def t70713 : CertTree := (.advance 8 10 t110404)
theorem t70713_ok : checkTreeNode 11 72 9 [3,0,8,0,1,5,0,4,7,2] [] [] t70713 = true := by
  dsimp only [t70713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110404_ok]
  decide +kernel
def t70712 : CertTree := (.conflictDup 0 2 7 9)
theorem t70712_ok : checkTreeNode 11 72 9 [3,8,0,0,1,5,0,4,7,2] [] [] t70712 = true := by
  decide +kernel
def t70711 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t70711_ok : checkTreeNode 11 72 9 [3,0,0,0,1,5,0,4,7,2] [8] [] t70711 = true := by
  decide +kernel
def t70710 : CertTree := (.branch false t110400 [(1,t110401),(3,t110402),(6,t110403)])
theorem t70710_ok : checkTreeNode 11 72 9 [3,0,7,0,1,5,0,4,8,2] [] [] t70710 = true := by
  dsimp only [t70710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110400_ok,t110401_ok,t110402_ok,t110403_ok]
  decide +kernel
def t70709 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70709_ok : checkTreeNode 11 72 9 [3,0,7,0,1,5,8,4,0,2] [] [] t70709 = true := by
  decide +kernel
def t70708 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t70708_ok : checkTreeNode 11 72 9 [3,0,7,8,1,5,0,4,0,2] [] [] t70708 = true := by
  decide +kernel
def t70707 : CertTree := (.branch false t110396 [(3,t110397),(6,t110398),(8,t110399)])
theorem t70707_ok : checkTreeNode 11 72 9 [3,8,7,0,1,5,0,4,0,2] [] [] t70707 = true := by
  dsimp only [t70707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110396_ok,t110397_ok,t110398_ok,t110399_ok]
  decide +kernel
def t70706 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70706_ok : checkTreeNode 11 72 9 [3,0,7,0,1,5,0,4,0,2] [8] [] t70706 = true := by
  decide +kernel
def t70705 : CertTree := (.conflictDup 0 2 8 10)
theorem t70705_ok : checkTreeNode 11 72 9 [3,7,0,0,1,5,0,4,8,2] [] [] t70705 = true := by
  decide +kernel
def t70704 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t70704_ok : checkTreeNode 11 72 9 [3,7,0,0,1,5,8,4,0,2] [] [] t70704 = true := by
  decide +kernel
def t70703 : CertTree := (.advance 3 5 t110395)
theorem t70703_ok : checkTreeNode 11 72 9 [3,7,0,8,1,5,0,4,0,2] [] [] t70703 = true := by
  dsimp only [t70703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110395_ok]
  decide +kernel
def t70702 : CertTree := (.branch false t110391 [(3,t110392),(6,t110393),(8,t110394)])
theorem t70702_ok : checkTreeNode 11 72 9 [3,7,8,0,1,5,0,4,0,2] [] [] t70702 = true := by
  dsimp only [t70702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110391_ok,t110392_ok,t110393_ok,t110394_ok]
  decide +kernel
def t70701 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70701_ok : checkTreeNode 11 72 9 [3,7,0,0,1,5,0,4,0,2] [8] [] t70701 = true := by
  decide +kernel
def t70700 : CertTree := (.advance 8 10 t110390)
theorem t70700_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,8,4,7,2] [] [] t70700 = true := by
  dsimp only [t70700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110390_ok]
  decide +kernel
def t70699 : CertTree := (.conflictDup 4 6 8 10)
theorem t70699_ok : checkTreeNode 11 72 9 [3,0,0,5,1,8,0,4,7,2] [] [] t70699 = true := by
  decide +kernel
def t70698 : CertTree := (.conflictDup 2 4 7 10)
theorem t70698_ok : checkTreeNode 11 72 9 [3,0,8,5,1,0,0,4,7,2] [] [] t70698 = true := by
  decide +kernel
def t70697 : CertTree := (.conflictDup 0 2 7 9)
theorem t70697_ok : checkTreeNode 11 72 9 [3,8,0,5,1,0,0,4,7,2] [] [] t70697 = true := by
  decide +kernel
def t70696 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t70696_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,0,4,7,2] [8] [] t70696 = true := by
  decide +kernel
def t70695 : CertTree := (.branch false t110386 [(1,t110387),(2,t110388),(5,t110389)])
theorem t70695_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,7,4,8,2] [] [] t70695 = true := by
  dsimp only [t70695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110386_ok,t110387_ok,t110388_ok,t110389_ok]
  decide +kernel
def t70694 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t70694_ok : checkTreeNode 11 72 9 [3,0,0,5,1,8,7,4,0,2] [] [] t70694 = true := by
  decide +kernel
def t70693 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x29290a1082)] [])
theorem t70693_ok : checkTreeNode 11 72 9 [3,0,8,5,1,0,7,4,0,2] [] [] t70693 = true := by
  decide +kernel
def t70692 : CertTree := (.conflictDup 0 2 6 8)
theorem t70692_ok : checkTreeNode 11 72 9 [3,8,0,5,1,0,7,4,0,2] [] [] t70692 = true := by
  decide +kernel
def t70691 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t70691_ok : checkTreeNode 11 72 9 [3,0,0,5,1,0,7,4,0,2] [8] [] t70691 = true := by
  decide +kernel
def t70690 : CertTree := (.branch false t110381 [(1,t110382),(2,t110383),(6,t110384),(8,t110385)])
theorem t70690_ok : checkTreeNode 11 72 9 [3,0,0,5,1,7,0,4,0,2] [] [] t70690 = true := by
  dsimp only [t70690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110381_ok,t110382_ok,t110383_ok,t110384_ok,t110385_ok]
  decide +kernel
def t70689 : CertTree := (.conflictDup 0 2 8 10)
theorem t70689_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,0,4,8,2] [] [] t70689 = true := by
  decide +kernel
def t70688 : CertTree := (.branch false t110377 [(2,t110378),(5,t110379),(8,t110380)])
theorem t70688_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,8,4,0,2] [] [] t70688 = true := by
  dsimp only [t70688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110377_ok,t110378_ok,t110379_ok,t110380_ok]
  decide +kernel
def t70687 : CertTree := (.advance 4 6 t110376)
theorem t70687_ok : checkTreeNode 11 72 9 [3,7,0,5,1,8,0,4,0,2] [] [] t70687 = true := by
  dsimp only [t70687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110376_ok]
  decide +kernel
def t70686 : CertTree := (.dual 10003 [(53,p 0x54a4a0aa6398a1cc40e61863083182),(263,p 0x1529282a88e62863103186),(947,p 0xa9494154473143188),(53,p 0xa9494134473143188),(263,p 0xa94940f3c63143188),(158,p 0x29291e318c),(316,p 0x94a4318c)] [])
theorem t70686_ok : checkTreeNode 11 72 9 [3,7,8,5,1,0,0,4,0,2] [] [] t70686 = true := by
  decide +kernel
def t70685 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70685_ok : checkTreeNode 11 72 9 [3,7,0,5,1,0,0,4,0,2] [8] [] t70685 = true := by
  decide +kernel
def t70684 : CertTree := (.branch false t110372 [(1,t110373),(3,t110374),(6,t110375)])
theorem t70684_ok : checkTreeNode 11 72 9 [3,0,5,0,1,6,0,4,8,2] [] [] t70684 = true := by
  dsimp only [t70684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110372_ok,t110373_ok,t110374_ok,t110375_ok]
  decide +kernel
def t70683 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70683_ok : checkTreeNode 11 72 9 [3,0,5,0,1,6,8,4,0,2] [] [] t70683 = true := by
  decide +kernel
def t70682 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t70682_ok : checkTreeNode 11 72 9 [3,0,5,8,1,6,0,4,0,2] [] [] t70682 = true := by
  decide +kernel
def t70681 : CertTree := (.branch false t110368 [(3,t110369),(6,t110370),(8,t110371)])
theorem t70681_ok : checkTreeNode 11 72 9 [3,8,5,0,1,6,0,4,0,2] [] [] t70681 = true := by
  dsimp only [t70681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110368_ok,t110369_ok,t110370_ok,t110371_ok]
  decide +kernel
def t70680 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70680_ok : checkTreeNode 11 72 9 [3,0,5,0,1,6,0,4,0,2] [8] [] t70680 = true := by
  decide +kernel
def t70679 : CertTree := (.advance 0 2 t110367)
theorem t70679_ok : checkTreeNode 11 72 9 [3,6,5,0,1,7,0,4,0,2] [] [] t70679 = true := by
  dsimp only [t70679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110367_ok]
  decide +kernel
def t70678 : CertTree := (.branch false t110363 [(3,t110364),(5,t110365),(8,t110366)])
theorem t70678_ok : checkTreeNode 11 72 9 [3,5,7,0,1,0,6,4,0,2] [] [] t70678 = true := by
  dsimp only [t70678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110363_ok,t110364_ok,t110365_ok,t110366_ok]
  decide +kernel
def t70677 : CertTree := (.branch false t110358 [(2,t110359),(3,t110360),(6,t110361),(8,t110362)])
theorem t70677_ok : checkTreeNode 11 72 9 [3,5,0,0,1,6,0,4,0,2] [] [] t70677 = true := by
  dsimp only [t70677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110358_ok,t110359_ok,t110360_ok,t110361_ok,t110362_ok]
  decide +kernel
def t70676 : CertTree := (.branch false t110353 [(2,t110354),(5,t110355),(6,t110356),(8,t110357)])
theorem t70676_ok : checkTreeNode 11 72 9 [3,5,0,6,1,0,0,4,0,2] [] [] t70676 = true := by
  dsimp only [t70676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110353_ok,t110354_ok,t110355_ok,t110356_ok,t110357_ok]
  decide +kernel
def t38792 : CertTree := (.branch false t70720 [(1,t70721),(2,t70722),(5,t70723),(8,t70724)])
theorem t38792_ok : checkTreeNode 11 72 8 [3,0,0,6,1,0,5,4,0,2] [] [] t38792 = true := by
  dsimp only [t38792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70720_ok,t70721_ok,t70722_ok,t70723_ok,t70724_ok]
  decide +kernel
def t38791 : CertTree := (.conflictDup 6 8 8 10)
theorem t38791_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,5,4,7,2] [] [] t38791 = true := by
  decide +kernel
def t38790 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t38790_ok : checkTreeNode 11 72 8 [3,0,6,0,1,7,5,4,0,2] [] [] t38790 = true := by
  decide +kernel
def t38789 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t38789_ok : checkTreeNode 11 72 8 [3,0,6,7,1,0,5,4,0,2] [] [] t38789 = true := by
  decide +kernel
def t38788 : CertTree := (.branch false t70716 [(3,t70717),(5,t70718),(8,t70719)])
theorem t38788_ok : checkTreeNode 11 72 8 [3,7,6,0,1,0,5,4,0,2] [] [] t38788 = true := by
  dsimp only [t38788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70716_ok,t70717_ok,t70718_ok,t70719_ok]
  decide +kernel
def t38787 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38787_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,5,4,0,2] [7] [] t38787 = true := by
  decide +kernel
def t38786 : CertTree := (.branch false t70711 [(1,t70712),(2,t70713),(3,t70714),(6,t70715)])
theorem t38786_ok : checkTreeNode 11 72 8 [3,0,0,0,1,5,0,4,7,2] [] [] t38786 = true := by
  dsimp only [t38786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70711_ok,t70712_ok,t70713_ok,t70714_ok,t70715_ok]
  decide +kernel
def t38785 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t38785_ok : checkTreeNode 11 72 8 [3,0,0,0,1,5,7,4,0,2] [] [] t38785 = true := by
  decide +kernel
def t38784 : CertTree := (.dual 9998 [(714,p 0xa94941528e614728839069a3082),(1429,p 0xa4a438a1082)] [])
theorem t38784_ok : checkTreeNode 11 72 8 [3,0,0,7,1,5,0,4,0,2] [] [] t38784 = true := by
  decide +kernel
def t38783 : CertTree := (.branch false t70706 [(1,t70707),(3,t70708),(6,t70709),(8,t70710)])
theorem t38783_ok : checkTreeNode 11 72 8 [3,0,7,0,1,5,0,4,0,2] [] [] t38783 = true := by
  dsimp only [t38783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70706_ok,t70707_ok,t70708_ok,t70709_ok,t70710_ok]
  decide +kernel
def t38782 : CertTree := (.branch false t70701 [(2,t70702),(3,t70703),(6,t70704),(8,t70705)])
theorem t38782_ok : checkTreeNode 11 72 8 [3,7,0,0,1,5,0,4,0,2] [] [] t38782 = true := by
  dsimp only [t38782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70701_ok,t70702_ok,t70703_ok,t70704_ok,t70705_ok]
  decide +kernel
def t38781 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t38781_ok : checkTreeNode 11 72 8 [3,0,0,0,1,5,0,4,0,2] [7] [] t38781 = true := by
  decide +kernel
def t38780 : CertTree := (.branch false t70696 [(1,t70697),(2,t70698),(5,t70699),(6,t70700)])
theorem t38780_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,0,4,7,2] [] [] t38780 = true := by
  dsimp only [t38780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70696_ok,t70697_ok,t70698_ok,t70699_ok,t70700_ok]
  decide +kernel
def t38779 : CertTree := (.branch false t70691 [(1,t70692),(2,t70693),(5,t70694),(8,t70695)])
theorem t38779_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,7,4,0,2] [] [] t38779 = true := by
  dsimp only [t38779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70691_ok,t70692_ok,t70693_ok,t70694_ok,t70695_ok]
  decide +kernel
def t38778 : CertTree := (.advance 4 6 t70690)
theorem t38778_ok : checkTreeNode 11 72 8 [3,0,0,5,1,7,0,4,0,2] [] [] t38778 = true := by
  dsimp only [t38778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70690_ok]
  decide +kernel
def t38777 : CertTree := (.dual 10001 [(667,p 0xa949415448314398818c3162882),(333,p 0xa9494153c7314318818c3162882),(1000,p 0x2a525044d18c50a1082)] [])
theorem t38777_ok : checkTreeNode 11 72 8 [3,0,7,5,1,0,0,4,0,2] [] [] t38777 = true := by
  decide +kernel
def t38776 : CertTree := (.branch false t70685 [(2,t70686),(5,t70687),(6,t70688),(8,t70689)])
theorem t38776_ok : checkTreeNode 11 72 8 [3,7,0,5,1,0,0,4,0,2] [] [] t38776 = true := by
  dsimp only [t38776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70685_ok,t70686_ok,t70687_ok,t70688_ok,t70689_ok]
  decide +kernel
def t38775 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t38775_ok : checkTreeNode 11 72 8 [3,0,0,5,1,0,0,4,0,2] [7] [] t38775 = true := by
  decide +kernel
def t38774 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38774_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,7,4,6,2] [] [] t38774 = true := by
  decide +kernel
def t38773 : CertTree := (.conflictDup 4 6 8 10)
theorem t38773_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,0,4,6,2] [] [] t38773 = true := by
  decide +kernel
def t38772 : CertTree := (.conflictDup 3 5 8 10)
theorem t38772_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,0,4,6,2] [] [] t38772 = true := by
  decide +kernel
def t38771 : CertTree := (.conflictDup 1 3 7 10)
theorem t38771_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,0,4,6,2] [] [] t38771 = true := by
  decide +kernel
def t38770 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38770_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,4,6,2] [7] [] t38770 = true := by
  decide +kernel
def t38769 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38769_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,6,4,7,2] [] [] t38769 = true := by
  decide +kernel
def t38768 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t38768_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,6,4,0,2] [] [] t38768 = true := by
  decide +kernel
def t38767 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t38767_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,6,4,0,2] [] [] t38767 = true := by
  decide +kernel
def t38766 : CertTree := (.conflictDup 0 2 6 8)
theorem t38766_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,6,4,0,2] [] [] t38766 = true := by
  decide +kernel
def t38765 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38765_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,6,4,0,2] [7] [] t38765 = true := by
  decide +kernel
def t38764 : CertTree := (.branch false t70680 [(1,t70681),(3,t70682),(6,t70683),(8,t70684)])
theorem t38764_ok : checkTreeNode 11 72 8 [3,0,5,0,1,6,0,4,0,2] [] [] t38764 = true := by
  dsimp only [t38764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70680_ok,t70681_ok,t70682_ok,t70683_ok,t70684_ok]
  decide +kernel
def t38763 : CertTree := (.conflictDup 0 2 8 10)
theorem t38763_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,0,4,7,2] [] [] t38763 = true := by
  decide +kernel
def t38762 : CertTree := (.conflictDup 1 3 6 8)
theorem t38762_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,7,4,0,2] [] [] t38762 = true := by
  decide +kernel
def t38761 : CertTree := (.advance 4 6 t70679)
theorem t38761_ok : checkTreeNode 11 72 8 [3,6,5,0,1,7,0,4,0,2] [] [] t38761 = true := by
  dsimp only [t38761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70679_ok]
  decide +kernel
def t38760 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38760_ok : checkTreeNode 11 72 8 [3,6,5,7,1,0,0,4,0,2] [] [] t38760 = true := by
  decide +kernel
def t38759 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38759_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,0,4,0,2] [7] [] t38759 = true := by
  decide +kernel
def t38758 : CertTree := (.dual 4 [(2,p 0x34631458e18c4)] [])
theorem t38758_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,6,4,7,2] [] [] t38758 = true := by
  decide +kernel
def t38757 : CertTree := (.conflictDup 0 2 4 6)
theorem t38757_ok : checkTreeNode 11 72 8 [3,5,0,0,1,7,6,4,0,2] [] [] t38757 = true := by
  decide +kernel
def t38756 : CertTree := (.conflictDup 0 2 3 5)
theorem t38756_ok : checkTreeNode 11 72 8 [3,5,0,7,1,0,6,4,0,2] [] [] t38756 = true := by
  decide +kernel
def t38755 : CertTree := (.advance 0 2 t70678)
theorem t38755_ok : checkTreeNode 11 72 8 [3,5,7,0,1,0,6,4,0,2] [] [] t38755 = true := by
  dsimp only [t38755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70678_ok]
  decide +kernel
def t38754 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t38754_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,6,4,0,2] [7] [] t38754 = true := by
  decide +kernel
def t38753 : CertTree := (.advance 0 2 t70677)
theorem t38753_ok : checkTreeNode 11 72 8 [3,5,0,0,1,6,0,4,0,2] [] [] t38753 = true := by
  dsimp only [t38753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70677_ok]
  decide +kernel
def t38752 : CertTree := (.advance 0 2 t70676)
theorem t38752_ok : checkTreeNode 11 72 8 [3,5,0,6,1,0,0,4,0,2] [] [] t38752 = true := by
  dsimp only [t38752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70676_ok]
  decide +kernel
def t38751 : CertTree := (.conflictDup 1 3 7 9)
theorem t38751_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,0,4,7,2] [] [] t38751 = true := by
  decide +kernel
def t38750 : CertTree := (.conflictDup 1 3 6 8)
theorem t38750_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,7,4,0,2] [] [] t38750 = true := by
  decide +kernel
def t38749 : CertTree := (.conflictDup 0 2 4 6)
theorem t38749_ok : checkTreeNode 11 72 8 [3,5,6,0,1,7,0,4,0,2] [] [] t38749 = true := by
  decide +kernel
def t38748 : CertTree := (.conflictDup 0 2 3 5)
theorem t38748_ok : checkTreeNode 11 72 8 [3,5,6,7,1,0,0,4,0,2] [] [] t38748 = true := by
  decide +kernel
def t38747 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38747_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,0,4,0,2] [7] [] t38747 = true := by
  decide +kernel
def t18612 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18612_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,5,4,6,2] [] [] t18612 = true := by
  decide +kernel
def t18611 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t18611_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,5,4,0,2] [] [] t18611 = true := by
  decide +kernel
def t18610 : CertTree := (.advance 3 5 t38792)
theorem t18610_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,5,4,0,2] [] [] t18610 = true := by
  dsimp only [t18610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38792_ok]
  decide +kernel
def t18609 : CertTree := (.branch false t38787 [(1,t38788),(3,t38789),(5,t38790),(8,t38791)])
theorem t18609_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,5,4,0,2] [] [] t18609 = true := by
  dsimp only [t18609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38787_ok,t38788_ok,t38789_ok,t38790_ok,t38791_ok]
  decide +kernel
def t18608 : CertTree := (.conflictDup 0 2 6 8)
theorem t18608_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,5,4,0,2] [] [] t18608 = true := by
  decide +kernel
def t18607 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18607_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,5,4,0,2] [6] [] t18607 = true := by
  decide +kernel
def t18606 : CertTree := (.branch false t38781 [(1,t38782),(2,t38783),(3,t38784),(6,t38785),(8,t38786)])
theorem t18606_ok : checkTreeNode 11 72 7 [3,0,0,0,1,5,0,4,0,2] [] [] t18606 = true := by
  dsimp only [t18606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38781_ok,t38782_ok,t38783_ok,t38784_ok,t38785_ok,t38786_ok]
  decide +kernel
def t18605 : CertTree := (.branch false t38775 [(1,t38776),(2,t38777),(5,t38778),(6,t38779),(8,t38780)])
theorem t18605_ok : checkTreeNode 11 72 7 [3,0,0,5,1,0,0,4,0,2] [] [] t18605 = true := by
  dsimp only [t18605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38775_ok,t38776_ok,t38777_ok,t38778_ok,t38779_ok,t38780_ok]
  decide +kernel
def t18604 : CertTree := (.branch false t38770 [(1,t38771),(3,t38772),(5,t38773),(6,t38774)])
theorem t18604_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,0,4,6,2] [] [] t18604 = true := by
  dsimp only [t18604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38770_ok,t38771_ok,t38772_ok,t38773_ok,t38774_ok]
  decide +kernel
def t18603 : CertTree := (.branch false t38765 [(1,t38766),(3,t38767),(5,t38768),(8,t38769)])
theorem t18603_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,6,4,0,2] [] [] t18603 = true := by
  dsimp only [t18603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38765_ok,t38766_ok,t38767_ok,t38768_ok,t38769_ok]
  decide +kernel
def t18602 : CertTree := (.advance 4 6 t38764)
theorem t18602_ok : checkTreeNode 11 72 7 [3,0,5,0,1,6,0,4,0,2] [] [] t18602 = true := by
  dsimp only [t18602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38764_ok]
  decide +kernel
def t18601 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18601_ok : checkTreeNode 11 72 7 [3,0,5,6,1,0,0,4,0,2] [] [] t18601 = true := by
  decide +kernel
def t18600 : CertTree := (.branch false t38759 [(3,t38760),(5,t38761),(6,t38762),(8,t38763)])
theorem t18600_ok : checkTreeNode 11 72 7 [3,6,5,0,1,0,0,4,0,2] [] [] t18600 = true := by
  dsimp only [t18600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38759_ok,t38760_ok,t38761_ok,t38762_ok,t38763_ok]
  decide +kernel
def t18599 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18599_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,0,4,0,2] [6] [] t18599 = true := by
  decide +kernel
def t18598 : CertTree := (.conflictDup 0 2 8 10)
theorem t18598_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,0,4,6,2] [] [] t18598 = true := by
  decide +kernel
def t18597 : CertTree := (.branch false t38754 [(2,t38755),(3,t38756),(5,t38757),(8,t38758)])
theorem t18597_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,6,4,0,2] [] [] t18597 = true := by
  dsimp only [t18597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38754_ok,t38755_ok,t38756_ok,t38757_ok,t38758_ok]
  decide +kernel
def t18596 : CertTree := (.advance 4 6 t38753)
theorem t18596_ok : checkTreeNode 11 72 7 [3,5,0,0,1,6,0,4,0,2] [] [] t18596 = true := by
  dsimp only [t18596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38753_ok]
  decide +kernel
def t18595 : CertTree := (.advance 3 5 t38752)
theorem t18595_ok : checkTreeNode 11 72 7 [3,5,0,6,1,0,0,4,0,2] [] [] t18595 = true := by
  dsimp only [t18595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38752_ok]
  decide +kernel
def t18594 : CertTree := (.branch false t38747 [(3,t38748),(5,t38749),(6,t38750),(8,t38751)])
theorem t18594_ok : checkTreeNode 11 72 7 [3,5,6,0,1,0,0,4,0,2] [] [] t18594 = true := by
  dsimp only [t18594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38747_ok,t38748_ok,t38749_ok,t38750_ok,t38751_ok]
  decide +kernel
def t18593 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18593_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,0,4,0,2] [6] [] t18593 = true := by
  decide +kernel
def t6769 : CertTree := (.branch false t18607 [(1,t18608),(2,t18609),(3,t18610),(5,t18611),(8,t18612)])
theorem t6769_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,5,4,0,2] [] [] t6769 = true := by
  dsimp only [t6769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18607_ok,t18608_ok,t18609_ok,t18610_ok,t18611_ok,t18612_ok]
  decide +kernel
def t6768 : CertTree := (.advance 4 6 t18606)
theorem t6768_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,0,4,0,2] [] [] t6768 = true := by
  dsimp only [t6768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18606_ok]
  decide +kernel
def t6767 : CertTree := (.advance 3 5 t18605)
theorem t6767_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,0,4,0,2] [] [] t6767 = true := by
  dsimp only [t6767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18605_ok]
  decide +kernel
def t6766 : CertTree := (.branch false t18599 [(1,t18600),(3,t18601),(5,t18602),(6,t18603),(8,t18604)])
theorem t6766_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,0,4,0,2] [] [] t6766 = true := by
  dsimp only [t6766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18599_ok,t18600_ok,t18601_ok,t18602_ok,t18603_ok,t18604_ok]
  decide +kernel
def t6765 : CertTree := (.branch false t18593 [(2,t18594),(3,t18595),(5,t18596),(6,t18597),(8,t18598)])
theorem t6765_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,0,4,0,2] [] [] t6765 = true := by
  dsimp only [t6765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18593_ok,t18594_ok,t18595_ok,t18596_ok,t18597_ok,t18598_ok]
  decide +kernel
end Pure11L72
