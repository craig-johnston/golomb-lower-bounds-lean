import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229317 : CertTree := (.conflictDup 2 4 6 9)
theorem t229317_ok : checkTreeNode 11 72 17 [1,5,16,8,11,4,14,3,7,2] [13] [] t229317 = true := by
  decide +kernel
def t229316 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229316_ok : checkTreeNode 11 72 17 [1,5,0,8,11,4,14,3,7,2] [16,13] [] t229316 = true := by
  decide +kernel
def t227307 : CertTree := (.branch false t229316 [(2,t229317)])
theorem t227307_ok : checkTreeNode 11 72 16 [1,5,0,8,11,4,14,3,7,2] [13] [] t227307 = true := by
  dsimp only [t227307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229316_ok,t229317_ok]
  decide +kernel
def t223563 : CertTree := (.advance 4 6 t227307)
theorem t223563_ok : checkTreeNode 11 72 15 [1,5,0,8,11,4,14,3,7,2] [13] [] t223563 = true := by
  dsimp only [t223563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227307_ok]
  decide +kernel
def t223562 : CertTree := (.conflictDup 1 3 3 5)
theorem t223562_ok : checkTreeNode 11 72 15 [1,5,14,8,11,4,0,3,7,2] [13] [] t223562 = true := by
  decide +kernel
def t223561 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223561_ok : checkTreeNode 11 72 15 [1,5,0,8,11,4,0,3,7,2] [14,13] [] t223561 = true := by
  decide +kernel
def t223560 : CertTree := (.conflictDup 1 3 6 8)
theorem t223560_ok : checkTreeNode 11 72 15 [1,11,6,0,4,9,14,3,5,2] [] [] t223560 = true := by
  decide +kernel
def t223559 : CertTree := (.conflictDup 0 3 3 5)
theorem t223559_ok : checkTreeNode 11 72 15 [1,11,6,14,4,9,0,3,5,2] [] [] t223559 = true := by
  decide +kernel
def t223558 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t223558_ok : checkTreeNode 11 72 15 [1,11,6,0,4,9,0,3,5,2] [14] [] t223558 = true := by
  decide +kernel
def t214677 : CertTree := (.conflictDup 2 5 6 9)
theorem t214677_ok : checkTreeNode 11 72 14 [1,0,5,7,10,4,13,3,6,2] [] [] t214677 = true := by
  decide +kernel
def t214676 : CertTree := (.conflictDup 0 2 4 6)
theorem t214676_ok : checkTreeNode 11 72 14 [1,13,5,7,10,4,0,3,6,2] [] [] t214676 = true := by
  decide +kernel
def t214675 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t214675_ok : checkTreeNode 11 72 14 [1,0,5,7,10,4,0,3,6,2] [13] [] t214675 = true := by
  decide +kernel
def t214674 : CertTree := (.conflictDup 3 5 6 9)
theorem t214674_ok : checkTreeNode 11 72 14 [1,5,0,8,13,4,11,3,7,2] [] [] t214674 = true := by
  decide +kernel
def t214673 : CertTree := (.conflictDup 2 4 6 9)
theorem t214673_ok : checkTreeNode 11 72 14 [1,5,13,8,0,4,11,3,7,2] [] [] t214673 = true := by
  decide +kernel
def t214672 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214672_ok : checkTreeNode 11 72 14 [1,5,0,8,0,4,11,3,7,2] [13] [] t214672 = true := by
  decide +kernel
def t214671 : CertTree := (.conflictDup 3 6 6 9)
theorem t214671_ok : checkTreeNode 11 72 14 [1,5,0,8,11,4,13,3,7,2] [] [] t214671 = true := by
  decide +kernel
def t214670 : CertTree := (.conflictDup 0 3 3 5)
theorem t214670_ok : checkTreeNode 11 72 14 [1,5,13,8,11,4,0,3,7,2] [] [] t214670 = true := by
  decide +kernel
def t214669 : CertTree := (.branch false t223561 [(2,t223562),(6,t223563)])
theorem t214669_ok : checkTreeNode 11 72 14 [1,5,0,8,11,4,0,3,7,2] [13] [] t214669 = true := by
  dsimp only [t214669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223561_ok,t223562_ok,t223563_ok]
  decide +kernel
def t214668 : CertTree := (.conflictDup 0 4 6 10)
theorem t214668_ok : checkTreeNode 11 72 14 [1,5,11,8,0,4,13,3,7,2] [] [] t214668 = true := by
  decide +kernel
def t214667 : CertTree := (.conflictDup 0 3 4 6)
theorem t214667_ok : checkTreeNode 11 72 14 [1,5,11,8,13,4,0,3,7,2] [] [] t214667 = true := by
  decide +kernel
def t214666 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t214666_ok : checkTreeNode 11 72 14 [1,5,11,8,0,4,0,3,7,2] [13] [] t214666 = true := by
  decide +kernel
def t214665 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t214665_ok : checkTreeNode 11 72 14 [1,5,0,9,8,4,7,3,13,2] [] [] t214665 = true := by
  decide +kernel
def t214664 : CertTree := (.conflictDup 2 4 4 8)
theorem t214664_ok : checkTreeNode 11 72 14 [1,5,13,9,8,4,7,3,0,2] [] [] t214664 = true := by
  decide +kernel
def t214663 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t214663_ok : checkTreeNode 11 72 14 [1,5,0,9,8,4,7,3,0,2] [13] [] t214663 = true := by
  decide +kernel
def t214662 : CertTree := (.branch false t223558 [(3,t223559),(6,t223560)])
theorem t214662_ok : checkTreeNode 11 72 14 [1,11,6,0,4,9,0,3,5,2] [] [] t214662 = true := by
  dsimp only [t214662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223558_ok,t223559_ok,t223560_ok]
  decide +kernel
def t196503 : CertTree := (.branch false t214675 [(1,t214676),(6,t214677)])
theorem t196503_ok : checkTreeNode 11 72 13 [1,0,5,7,10,4,0,3,6,2] [] [] t196503 = true := by
  dsimp only [t196503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214675_ok,t214676_ok,t214677_ok]
  decide +kernel
def t196502 : CertTree := (.branch false t214672 [(2,t214673),(4,t214674)])
theorem t196502_ok : checkTreeNode 11 72 13 [1,5,0,8,0,4,11,3,7,2] [] [] t196502 = true := by
  dsimp only [t196502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214672_ok,t214673_ok,t214674_ok]
  decide +kernel
def t196501 : CertTree := (.branch false t214669 [(2,t214670),(6,t214671)])
theorem t196501_ok : checkTreeNode 11 72 13 [1,5,0,8,11,4,0,3,7,2] [] [] t196501 = true := by
  dsimp only [t196501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214669_ok,t214670_ok,t214671_ok]
  decide +kernel
def t196500 : CertTree := (.branch false t214666 [(4,t214667),(6,t214668)])
theorem t196500_ok : checkTreeNode 11 72 13 [1,5,11,8,0,4,0,3,7,2] [] [] t196500 = true := by
  dsimp only [t196500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214666_ok,t214667_ok,t214668_ok]
  decide +kernel
def t196499 : CertTree := (.branch false t214663 [(2,t214664),(8,t214665)])
theorem t196499_ok : checkTreeNode 11 72 13 [1,5,0,9,8,4,7,3,0,2] [] [] t196499 = true := by
  dsimp only [t196499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214663_ok,t214664_ok,t214665_ok]
  decide +kernel
def t196498 : CertTree := (.conflictDup 5 8 8 10)
theorem t196498_ok : checkTreeNode 11 72 13 [1,5,0,8,9,4,7,3,12,2] [] [] t196498 = true := by
  decide +kernel
def t196497 : CertTree := (.conflictDup 2 4 4 7)
theorem t196497_ok : checkTreeNode 11 72 13 [1,5,12,8,9,4,7,3,0,2] [] [] t196497 = true := by
  decide +kernel
def t196496 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196496_ok : checkTreeNode 11 72 13 [1,5,0,8,9,4,7,3,0,2] [12] [] t196496 = true := by
  decide +kernel
def t196495 : CertTree := (.conflictDup 0 3 6 8)
theorem t196495_ok : checkTreeNode 11 72 13 [1,5,9,7,0,4,12,3,8,2] [] [] t196495 = true := by
  decide +kernel
def t196494 : CertTree := (.conflictDup 2 4 4 6)
theorem t196494_ok : checkTreeNode 11 72 13 [1,5,9,7,12,4,0,3,8,2] [] [] t196494 = true := by
  decide +kernel
def t196493 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t196493_ok : checkTreeNode 11 72 13 [1,5,9,7,0,4,0,3,8,2] [12] [] t196493 = true := by
  decide +kernel
def t196492 : CertTree := (.dual 4 [(1,p 0xe1882)] [])
theorem t196492_ok : checkTreeNode 11 72 13 [1,0,6,12,4,9,11,3,5,2] [] [] t196492 = true := by
  decide +kernel
def t196491 : CertTree := (.conflictDup 0 3 6 9)
theorem t196491_ok : checkTreeNode 11 72 13 [1,12,6,0,4,9,11,3,5,2] [] [] t196491 = true := by
  decide +kernel
def t196490 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t196490_ok : checkTreeNode 11 72 13 [1,0,6,0,4,9,11,3,5,2] [12] [] t196490 = true := by
  decide +kernel
def t196489 : CertTree := (.conflictDup 3 5 6 8)
theorem t196489_ok : checkTreeNode 11 72 13 [1,0,6,11,4,9,12,3,5,2] [] [] t196489 = true := by
  decide +kernel
def t196488 : CertTree := (.conflictDup 0 2 4 6)
theorem t196488_ok : checkTreeNode 11 72 13 [1,12,6,11,4,9,0,3,5,2] [] [] t196488 = true := by
  decide +kernel
def t196487 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196487_ok : checkTreeNode 11 72 13 [1,0,6,11,4,9,0,3,5,2] [12] [] t196487 = true := by
  decide +kernel
def t196486 : CertTree := (.advance 4 6 t214662)
theorem t196486_ok : checkTreeNode 11 72 13 [1,11,6,0,4,9,0,3,5,2] [] [] t196486 = true := by
  dsimp only [t196486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214662_ok]
  decide +kernel
def t168061 : CertTree := (.advance 2 4 t196503)
theorem t168061_ok : checkTreeNode 11 72 12 [1,0,5,7,10,4,0,3,6,2] [] [] t168061 = true := by
  dsimp only [t168061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196503_ok]
  decide +kernel
def t168060 : CertTree := (.advance 7 10 t196502)
theorem t168060_ok : checkTreeNode 11 72 12 [1,5,0,8,0,4,11,3,7,2] [] [] t168060 = true := by
  dsimp only [t168060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196502_ok]
  decide +kernel
def t168059 : CertTree := (.advance 7 10 t196501)
theorem t168059_ok : checkTreeNode 11 72 12 [1,5,0,8,11,4,0,3,7,2] [] [] t168059 = true := by
  dsimp only [t168059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196501_ok]
  decide +kernel
def t168058 : CertTree := (.advance 7 10 t196500)
theorem t168058_ok : checkTreeNode 11 72 12 [1,5,11,8,0,4,0,3,7,2] [] [] t168058 = true := by
  dsimp only [t168058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196500_ok]
  decide +kernel
def t168057 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t168057_ok : checkTreeNode 11 72 12 [1,5,0,8,0,4,0,3,7,2] [11] [] t168057 = true := by
  decide +kernel
def t168056 : CertTree := (.advance 4 6 t196499)
theorem t168056_ok : checkTreeNode 11 72 12 [1,5,0,9,8,4,7,3,0,2] [] [] t168056 = true := by
  dsimp only [t168056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196499_ok]
  decide +kernel
def t168055 : CertTree := (.branch false t196496 [(2,t196497),(8,t196498)])
theorem t168055_ok : checkTreeNode 11 72 12 [1,5,0,8,9,4,7,3,0,2] [] [] t168055 = true := by
  dsimp only [t168055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196496_ok,t196497_ok,t196498_ok]
  decide +kernel
def t168054 : CertTree := (.branch false t196493 [(4,t196494),(6,t196495)])
theorem t168054_ok : checkTreeNode 11 72 12 [1,5,9,7,0,4,0,3,8,2] [] [] t168054 = true := by
  dsimp only [t168054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196493_ok,t196494_ok,t196495_ok]
  decide +kernel
def t168053 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t168053_ok : checkTreeNode 11 72 12 [1,0,6,0,4,11,9,3,5,2] [] [] t168053 = true := by
  decide +kernel
def t168052 : CertTree := (.conflictDup 2 4 6 9)
theorem t168052_ok : checkTreeNode 11 72 12 [1,0,6,11,4,0,9,3,5,2] [] [] t168052 = true := by
  decide +kernel
def t168051 : CertTree := (.conflictDup 1 3 6 9)
theorem t168051_ok : checkTreeNode 11 72 12 [1,11,6,0,4,0,9,3,5,2] [] [] t168051 = true := by
  decide +kernel
def t168050 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t168050_ok : checkTreeNode 11 72 12 [1,0,6,0,4,0,9,3,5,2] [11] [] t168050 = true := by
  decide +kernel
def t168049 : CertTree := (.branch false t196490 [(1,t196491),(3,t196492)])
theorem t168049_ok : checkTreeNode 11 72 12 [1,0,6,0,4,9,11,3,5,2] [] [] t168049 = true := by
  dsimp only [t168049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196490_ok,t196491_ok,t196492_ok]
  decide +kernel
def t168048 : CertTree := (.branch false t196487 [(1,t196488),(6,t196489)])
theorem t168048_ok : checkTreeNode 11 72 12 [1,0,6,11,4,9,0,3,5,2] [] [] t168048 = true := by
  dsimp only [t168048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196487_ok,t196488_ok,t196489_ok]
  decide +kernel
def t168047 : CertTree := (.advance 0 2 t196486)
theorem t168047_ok : checkTreeNode 11 72 12 [1,11,6,0,4,9,0,3,5,2] [] [] t168047 = true := by
  dsimp only [t168047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196486_ok]
  decide +kernel
def t168046 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t168046_ok : checkTreeNode 11 72 12 [1,0,6,0,4,9,0,3,5,2] [11] [] t168046 = true := by
  decide +kernel
def t168045 : CertTree := (.conflictDup 2 5 6 9)
theorem t168045_ok : checkTreeNode 11 72 12 [1,0,6,9,4,0,11,3,5,2] [] [] t168045 = true := by
  decide +kernel
def t168044 : CertTree := (.conflictDup 2 4 4 6)
theorem t168044_ok : checkTreeNode 11 72 12 [1,0,6,9,4,11,0,3,5,2] [] [] t168044 = true := by
  decide +kernel
def t168043 : CertTree := (.dual 2 [(1,p 0x89a318a)] [])
theorem t168043_ok : checkTreeNode 11 72 12 [1,11,6,9,4,0,0,3,5,2] [] [] t168043 = true := by
  decide +kernel
def t168042 : CertTree := (.dual 16 [(1,p 0x154c9314318818c3162882),(2,p 0x4cd18c50e1082),(1,p 0xd18c50a1082)] [])
theorem t168042_ok : checkTreeNode 11 72 12 [1,0,6,9,4,0,0,3,5,2] [11] [] t168042 = true := by
  decide +kernel
def t168041 : CertTree := (.conflictDup 3 5 8 10)
theorem t168041_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,5,3,11,2] [] [] t168041 = true := by
  decide +kernel
def t168040 : CertTree := (.conflictDup 0 3 5 8)
theorem t168040_ok : checkTreeNode 11 72 12 [1,6,11,9,4,10,5,3,0,2] [] [] t168040 = true := by
  decide +kernel
def t168039 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168039_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,5,3,0,2] [11] [] t168039 = true := by
  decide +kernel
def t168038 : CertTree := (.conflictDup 3 5 8 10)
theorem t168038_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,5,3,11,2] [] [] t168038 = true := by
  decide +kernel
def t168037 : CertTree := (.conflictDup 2 4 5 8)
theorem t168037_ok : checkTreeNode 11 72 12 [1,6,10,9,4,11,5,3,0,2] [] [] t168037 = true := by
  decide +kernel
def t168036 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168036_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,5,3,0,2] [11] [] t168036 = true := by
  decide +kernel
def t168035 : CertTree := (.conflictDup 0 3 7 10)
theorem t168035_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,5,3,11,2] [] [] t168035 = true := by
  decide +kernel
def t168034 : CertTree := (.conflictDup 2 4 5 8)
theorem t168034_ok : checkTreeNode 11 72 12 [1,6,9,10,4,11,5,3,0,2] [] [] t168034 = true := by
  decide +kernel
def t168033 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168033_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,5,3,0,2] [11] [] t168033 = true := by
  decide +kernel
def t131511 : CertTree := (.dual 4 [(1,p 0xd14a40e1882),(1,p 0x294a)] [])
theorem t131511_ok : checkTreeNode 11 72 11 [1,0,5,7,0,4,10,3,6,2] [] [] t131511 = true := by
  decide +kernel
def t131510 : CertTree := (.advance 7 10 t168061)
theorem t131510_ok : checkTreeNode 11 72 11 [1,0,5,7,10,4,0,3,6,2] [] [] t131510 = true := by
  dsimp only [t131510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168061_ok]
  decide +kernel
def t131509 : CertTree := (.conflictDup 0 2 7 10)
theorem t131509_ok : checkTreeNode 11 72 11 [1,10,5,7,0,4,0,3,6,2] [] [] t131509 = true := by
  decide +kernel
def t131508 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t131508_ok : checkTreeNode 11 72 11 [1,0,5,7,0,4,0,3,6,2] [10] [] t131508 = true := by
  decide +kernel
def t131507 : CertTree := (.branch false t168057 [(2,t168058),(4,t168059),(6,t168060)])
theorem t131507_ok : checkTreeNode 11 72 11 [1,5,0,8,0,4,0,3,7,2] [] [] t131507 = true := by
  dsimp only [t131507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168057_ok,t168058_ok,t168059_ok,t168060_ok]
  decide +kernel
def t131506 : CertTree := (.advance 5 7 t168056)
theorem t131506_ok : checkTreeNode 11 72 11 [1,5,0,9,8,4,7,3,0,2] [] [] t131506 = true := by
  dsimp only [t131506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168056_ok]
  decide +kernel
def t131505 : CertTree := (.advance 5 7 t168055)
theorem t131505_ok : checkTreeNode 11 72 11 [1,5,0,8,9,4,7,3,0,2] [] [] t131505 = true := by
  dsimp only [t131505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168055_ok]
  decide +kernel
def t131504 : CertTree := (.conflictDup 6 8 8 10)
theorem t131504_ok : checkTreeNode 11 72 11 [1,5,0,8,7,4,9,3,10,2] [] [] t131504 = true := by
  decide +kernel
def t131503 : CertTree := (.conflictDup 0 3 5 8)
theorem t131503_ok : checkTreeNode 11 72 11 [1,5,10,8,7,4,9,3,0,2] [] [] t131503 = true := by
  decide +kernel
def t131502 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131502_ok : checkTreeNode 11 72 11 [1,5,0,8,7,4,9,3,0,2] [10] [] t131502 = true := by
  decide +kernel
def t131501 : CertTree := (.conflictDup 1 3 7 9)
theorem t131501_ok : checkTreeNode 11 72 11 [1,5,8,9,7,4,0,3,10,2] [] [] t131501 = true := by
  decide +kernel
def t131500 : CertTree := (.conflictDup 1 3 6 8)
theorem t131500_ok : checkTreeNode 11 72 11 [1,5,8,9,7,4,10,3,0,2] [] [] t131500 = true := by
  decide +kernel
def t131499 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t131499_ok : checkTreeNode 11 72 11 [1,5,8,9,7,4,0,3,0,2] [10] [] t131499 = true := by
  decide +kernel
def t131498 : CertTree := (.advance 7 9 t168054)
theorem t131498_ok : checkTreeNode 11 72 11 [1,5,9,7,0,4,0,3,8,2] [] [] t131498 = true := by
  dsimp only [t131498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168054_ok]
  decide +kernel
def t131497 : CertTree := (.conflictDup 5 7 8 10)
theorem t131497_ok : checkTreeNode 11 72 11 [1,5,0,7,9,4,8,3,10,2] [] [] t131497 = true := by
  decide +kernel
def t131496 : CertTree := (.conflictDup 1 3 5 8)
theorem t131496_ok : checkTreeNode 11 72 11 [1,5,10,7,9,4,8,3,0,2] [] [] t131496 = true := by
  decide +kernel
def t131495 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131495_ok : checkTreeNode 11 72 11 [1,5,0,7,9,4,8,3,0,2] [10] [] t131495 = true := by
  decide +kernel
def t131494 : CertTree := (.branch false t168050 [(1,t168051),(3,t168052),(5,t168053)])
theorem t131494_ok : checkTreeNode 11 72 11 [1,0,6,0,4,0,9,3,5,2] [] [] t131494 = true := by
  dsimp only [t131494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168050_ok,t168051_ok,t168052_ok,t168053_ok]
  decide +kernel
def t131493 : CertTree := (.branch false t168046 [(1,t168047),(3,t168048),(6,t168049)])
theorem t131493_ok : checkTreeNode 11 72 11 [1,0,6,0,4,9,0,3,5,2] [] [] t131493 = true := by
  dsimp only [t131493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168046_ok,t168047_ok,t168048_ok,t168049_ok]
  decide +kernel
def t131492 : CertTree := (.branch false t168042 [(1,t168043),(5,t168044),(6,t168045)])
theorem t131492_ok : checkTreeNode 11 72 11 [1,0,6,9,4,0,0,3,5,2] [] [] t131492 = true := by
  dsimp only [t131492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168042_ok,t168043_ok,t168044_ok,t168045_ok]
  decide +kernel
def t131491 : CertTree := (.conflictDup 4 6 7 10)
theorem t131491_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,5,3,9,2] [] [] t131491 = true := by
  decide +kernel
def t131490 : CertTree := (.conflictDup 3 5 7 10)
theorem t131490_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,5,3,9,2] [] [] t131490 = true := by
  decide +kernel
def t131489 : CertTree := (.conflictDup 0 3 6 9)
theorem t131489_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,5,3,9,2] [] [] t131489 = true := by
  decide +kernel
def t131488 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t131488_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,5,3,9,2] [10] [] t131488 = true := by
  decide +kernel
def t131487 : CertTree := (.conflictDup 4 6 7 9)
theorem t131487_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,5,3,10,2] [] [] t131487 = true := by
  decide +kernel
def t131486 : CertTree := (.conflictDup 3 5 5 7)
theorem t131486_ok : checkTreeNode 11 72 11 [1,6,0,10,4,9,5,3,0,2] [] [] t131486 = true := by
  decide +kernel
def t131485 : CertTree := (.conflictDup 0 3 5 8)
theorem t131485_ok : checkTreeNode 11 72 11 [1,6,10,0,4,9,5,3,0,2] [] [] t131485 = true := by
  decide +kernel
def t131484 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131484_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,5,3,0,2] [10] [] t131484 = true := by
  decide +kernel
def t131483 : CertTree := (.conflictDup 3 5 7 9)
theorem t131483_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,5,3,10,2] [] [] t131483 = true := by
  decide +kernel
def t131482 : CertTree := (.branch false t168039 [(2,t168040),(8,t168041)])
theorem t131482_ok : checkTreeNode 11 72 11 [1,6,0,9,4,10,5,3,0,2] [] [] t131482 = true := by
  dsimp only [t131482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168039_ok,t168040_ok,t168041_ok]
  decide +kernel
def t131481 : CertTree := (.branch false t168036 [(5,t168037),(8,t168038)])
theorem t131481_ok : checkTreeNode 11 72 11 [1,6,10,9,4,0,5,3,0,2] [] [] t131481 = true := by
  dsimp only [t131481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168036_ok,t168037_ok,t168038_ok]
  decide +kernel
def t131480 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131480_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,5,3,0,2] [10] [] t131480 = true := by
  decide +kernel
def t131479 : CertTree := (.conflictDup 1 3 7 10)
theorem t131479_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,5,3,10,2] [] [] t131479 = true := by
  decide +kernel
def t131478 : CertTree := (.conflictDup 1 3 5 7)
theorem t131478_ok : checkTreeNode 11 72 11 [1,6,9,0,4,10,5,3,0,2] [] [] t131478 = true := by
  decide +kernel
def t131477 : CertTree := (.branch false t168033 [(5,t168034),(8,t168035)])
theorem t131477_ok : checkTreeNode 11 72 11 [1,6,9,10,4,0,5,3,0,2] [] [] t131477 = true := by
  dsimp only [t131477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168033_ok,t168034_ok,t168035_ok]
  decide +kernel
def t131476 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131476_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,5,3,0,2] [10] [] t131476 = true := by
  decide +kernel
def t91906 : CertTree := (.branch false t131508 [(1,t131509),(4,t131510),(6,t131511)])
theorem t91906_ok : checkTreeNode 11 72 10 [1,0,5,7,0,4,0,3,6,2] [] [] t91906 = true := by
  dsimp only [t91906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131508_ok,t131509_ok,t131510_ok,t131511_ok]
  decide +kernel
def t91905 : CertTree := (.conflictDup 1 3 7 9)
theorem t91905_ok : checkTreeNode 11 72 10 [1,7,5,0,6,4,0,3,9,2] [] [] t91905 = true := by
  decide +kernel
def t91904 : CertTree := (.conflictDup 1 3 6 8)
theorem t91904_ok : checkTreeNode 11 72 10 [1,7,5,0,6,4,9,3,0,2] [] [] t91904 = true := by
  decide +kernel
def t91903 : CertTree := (.dual 10000 [(1364,p 0x2a525044839839ca),(454,p 0x1529282241cc),(682,p 0x1529281e39cc)] [])
theorem t91903_ok : checkTreeNode 11 72 10 [1,7,5,9,6,4,0,3,0,2] [] [] t91903 = true := by
  decide +kernel
def t91902 : CertTree := (.dual 10001 [(455,p 0x54a4a0890730739468a41842082102),(909,p 0x1529282241cc1ce51a2106),(454,p 0xa94941120e61a2106),(682,p 0x2a52503c73982908)] [])
theorem t91902_ok : checkTreeNode 11 72 10 [1,7,5,0,6,4,0,3,0,2] [9] [] t91902 = true := by
  decide +kernel
def t91901 : CertTree := (.conflictDup 2 4 8 10)
theorem t91901_ok : checkTreeNode 11 72 10 [1,7,5,6,0,4,0,3,9,2] [] [] t91901 = true := by
  decide +kernel
def t91900 : CertTree := (.conflictDup 1 3 6 8)
theorem t91900_ok : checkTreeNode 11 72 10 [1,7,5,6,0,4,9,3,0,2] [] [] t91900 = true := by
  decide +kernel
def t91899 : CertTree := (.conflictDup 0 3 4 6)
theorem t91899_ok : checkTreeNode 11 72 10 [1,7,5,6,9,4,0,3,0,2] [] [] t91899 = true := by
  decide +kernel
def t91898 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91898_ok : checkTreeNode 11 72 10 [1,7,5,6,0,4,0,3,0,2] [9] [] t91898 = true := by
  decide +kernel
def t91897 : CertTree := (.conflictDup 1 3 8 10)
theorem t91897_ok : checkTreeNode 11 72 10 [1,6,5,8,0,4,0,3,9,2] [] [] t91897 = true := by
  decide +kernel
def t91896 : CertTree := (.conflictDup 0 3 6 8)
theorem t91896_ok : checkTreeNode 11 72 10 [1,6,5,8,0,4,9,3,0,2] [] [] t91896 = true := by
  decide +kernel
def t91895 : CertTree := (.conflictDup 2 4 4 6)
theorem t91895_ok : checkTreeNode 11 72 10 [1,6,5,8,9,4,0,3,0,2] [] [] t91895 = true := by
  decide +kernel
def t91894 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91894_ok : checkTreeNode 11 72 10 [1,6,5,8,0,4,0,3,0,2] [9] [] t91894 = true := by
  decide +kernel
def t91893 : CertTree := (.advance 7 9 t131507)
theorem t91893_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,0,3,7,2] [] [] t91893 = true := by
  dsimp only [t91893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131507_ok]
  decide +kernel
def t91892 : CertTree := (.conflictDup 5 7 8 10)
theorem t91892_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,7,3,9,2] [] [] t91892 = true := by
  decide +kernel
def t91891 : CertTree := (.advance 6 8 t131506)
theorem t91891_ok : checkTreeNode 11 72 10 [1,5,0,9,8,4,7,3,0,2] [] [] t91891 = true := by
  dsimp only [t91891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131506_ok]
  decide +kernel
def t91890 : CertTree := (.conflictDup 1 3 5 8)
theorem t91890_ok : checkTreeNode 11 72 10 [1,5,9,0,8,4,7,3,0,2] [] [] t91890 = true := by
  decide +kernel
def t91889 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t91889_ok : checkTreeNode 11 72 10 [1,5,0,0,8,4,7,3,0,2] [9] [] t91889 = true := by
  decide +kernel
def t91888 : CertTree := (.conflictDup 5 7 8 10)
theorem t91888_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,7,3,9,2] [] [] t91888 = true := by
  decide +kernel
def t91887 : CertTree := (.advance 6 8 t131505)
theorem t91887_ok : checkTreeNode 11 72 10 [1,5,0,8,9,4,7,3,0,2] [] [] t91887 = true := by
  dsimp only [t91887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131505_ok]
  decide +kernel
def t91886 : CertTree := (.conflictDup 1 3 5 8)
theorem t91886_ok : checkTreeNode 11 72 10 [1,5,9,8,0,4,7,3,0,2] [] [] t91886 = true := by
  decide +kernel
def t91885 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91885_ok : checkTreeNode 11 72 10 [1,5,0,8,0,4,7,3,0,2] [9] [] t91885 = true := by
  decide +kernel
def t91884 : CertTree := (.conflictDup 4 6 8 10)
theorem t91884_ok : checkTreeNode 11 72 10 [1,5,0,8,7,4,0,3,9,2] [] [] t91884 = true := by
  decide +kernel
def t91883 : CertTree := (.branch false t131502 [(2,t131503),(8,t131504)])
theorem t91883_ok : checkTreeNode 11 72 10 [1,5,0,8,7,4,9,3,0,2] [] [] t91883 = true := by
  dsimp only [t91883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131502_ok,t131503_ok,t131504_ok]
  decide +kernel
def t91882 : CertTree := (.conflictDup 0 3 3 5)
theorem t91882_ok : checkTreeNode 11 72 10 [1,5,9,8,7,4,0,3,0,2] [] [] t91882 = true := by
  decide +kernel
def t91881 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t91881_ok : checkTreeNode 11 72 10 [1,5,0,8,7,4,0,3,0,2] [9] [] t91881 = true := by
  decide +kernel
def t91880 : CertTree := (.conflictDup 4 6 8 10)
theorem t91880_ok : checkTreeNode 11 72 10 [1,5,8,0,7,4,0,3,9,2] [] [] t91880 = true := by
  decide +kernel
def t91879 : CertTree := (.conflictDup 1 3 5 7)
theorem t91879_ok : checkTreeNode 11 72 10 [1,5,8,0,7,4,9,3,0,2] [] [] t91879 = true := by
  decide +kernel
def t91878 : CertTree := (.branch false t131499 [(6,t131500),(8,t131501)])
theorem t91878_ok : checkTreeNode 11 72 10 [1,5,8,9,7,4,0,3,0,2] [] [] t91878 = true := by
  dsimp only [t91878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131499_ok,t131500_ok,t131501_ok]
  decide +kernel
def t91877 : CertTree := (.dual 10001 [(455,p 0x54a4a0890730739468a41842082102),(909,p 0x1529282241cc1ce51a2106),(454,p 0xa94941120e61a2106),(682,p 0x2a52503c73982908)] [])
theorem t91877_ok : checkTreeNode 11 72 10 [1,5,8,0,7,4,0,3,0,2] [9] [] t91877 = true := by
  decide +kernel
def t91876 : CertTree := (.conflictDup 5 7 7 10)
theorem t91876_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,9,3,8,2] [] [] t91876 = true := by
  decide +kernel
def t91875 : CertTree := (.conflictDup 4 6 7 10)
theorem t91875_ok : checkTreeNode 11 72 10 [1,5,0,7,9,4,0,3,8,2] [] [] t91875 = true := by
  decide +kernel
def t91874 : CertTree := (.advance 8 10 t131498)
theorem t91874_ok : checkTreeNode 11 72 10 [1,5,9,7,0,4,0,3,8,2] [] [] t91874 = true := by
  dsimp only [t91874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131498_ok]
  decide +kernel
def t91873 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t91873_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,0,3,8,2] [9] [] t91873 = true := by
  decide +kernel
def t91872 : CertTree := (.conflictDup 6 8 8 10)
theorem t91872_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,8,3,9,2] [] [] t91872 = true := by
  decide +kernel
def t91871 : CertTree := (.branch false t131495 [(2,t131496),(8,t131497)])
theorem t91871_ok : checkTreeNode 11 72 10 [1,5,0,7,9,4,8,3,0,2] [] [] t91871 = true := by
  dsimp only [t91871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131495_ok,t131496_ok,t131497_ok]
  decide +kernel
def t91870 : CertTree := (.conflictDup 0 3 5 8)
theorem t91870_ok : checkTreeNode 11 72 10 [1,5,9,7,0,4,8,3,0,2] [] [] t91870 = true := by
  decide +kernel
def t91869 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91869_ok : checkTreeNode 11 72 10 [1,5,0,7,0,4,8,3,0,2] [9] [] t91869 = true := by
  decide +kernel
def t91868 : CertTree := (.conflictDup 4 6 7 9)
theorem t91868_ok : checkTreeNode 11 72 10 [1,5,0,7,8,4,0,3,9,2] [] [] t91868 = true := by
  decide +kernel
def t91867 : CertTree := (.conflictDup 4 6 6 8)
theorem t91867_ok : checkTreeNode 11 72 10 [1,5,0,7,8,4,9,3,0,2] [] [] t91867 = true := by
  decide +kernel
def t91866 : CertTree := (.conflictDup 0 3 3 5)
theorem t91866_ok : checkTreeNode 11 72 10 [1,5,9,7,8,4,0,3,0,2] [] [] t91866 = true := by
  decide +kernel
def t91865 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t91865_ok : checkTreeNode 11 72 10 [1,5,0,7,8,4,0,3,0,2] [9] [] t91865 = true := by
  decide +kernel
def t91864 : CertTree := (.conflictDup 0 3 7 10)
theorem t91864_ok : checkTreeNode 11 72 10 [1,5,8,7,0,4,0,3,9,2] [] [] t91864 = true := by
  decide +kernel
def t91863 : CertTree := (.conflictDup 1 3 5 7)
theorem t91863_ok : checkTreeNode 11 72 10 [1,5,8,7,0,4,9,3,0,2] [] [] t91863 = true := by
  decide +kernel
def t91862 : CertTree := (.conflictDup 1 3 4 6)
theorem t91862_ok : checkTreeNode 11 72 10 [1,5,8,7,9,4,0,3,0,2] [] [] t91862 = true := by
  decide +kernel
def t91861 : CertTree := (.dual 10001 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462902946)] [])
theorem t91861_ok : checkTreeNode 11 72 10 [1,5,8,7,0,4,0,3,0,2] [9] [] t91861 = true := by
  decide +kernel
def t91860 : CertTree := (.conflictDup 1 3 7 9)
theorem t91860_ok : checkTreeNode 11 72 10 [1,5,7,8,0,4,0,3,9,2] [] [] t91860 = true := by
  decide +kernel
def t91859 : CertTree := (.conflictDup 1 3 6 8)
theorem t91859_ok : checkTreeNode 11 72 10 [1,5,7,8,0,4,9,3,0,2] [] [] t91859 = true := by
  decide +kernel
def t91858 : CertTree := (.conflictDup 0 3 4 6)
theorem t91858_ok : checkTreeNode 11 72 10 [1,5,7,8,9,4,0,3,0,2] [] [] t91858 = true := by
  decide +kernel
def t91857 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91857_ok : checkTreeNode 11 72 10 [1,5,7,8,0,4,0,3,0,2] [9] [] t91857 = true := by
  decide +kernel
def t91856 : CertTree := (.advance 7 10 t131494)
theorem t91856_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,9,3,5,2] [] [] t91856 = true := by
  dsimp only [t91856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131494_ok]
  decide +kernel
def t91855 : CertTree := (.advance 7 10 t131493)
theorem t91855_ok : checkTreeNode 11 72 10 [1,0,6,0,4,9,0,3,5,2] [] [] t91855 = true := by
  dsimp only [t91855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131493_ok]
  decide +kernel
def t91854 : CertTree := (.advance 7 10 t131492)
theorem t91854_ok : checkTreeNode 11 72 10 [1,0,6,9,4,0,0,3,5,2] [] [] t91854 = true := by
  dsimp only [t91854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131492_ok]
  decide +kernel
def t91853 : CertTree := (.conflictDup 0 2 7 10)
theorem t91853_ok : checkTreeNode 11 72 10 [1,9,6,0,4,0,0,3,5,2] [] [] t91853 = true := by
  decide +kernel
def t91852 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t91852_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,0,3,5,2] [9] [] t91852 = true := by
  decide +kernel
def t91851 : CertTree := (.conflictDup 2 5 6 9)
theorem t91851_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,5,3,9,2] [] [] t91851 = true := by
  decide +kernel
def t91850 : CertTree := (.conflictDup 2 5 5 8)
theorem t91850_ok : checkTreeNode 11 72 10 [1,0,7,6,4,9,5,3,0,2] [] [] t91850 = true := by
  decide +kernel
def t91849 : CertTree := (.conflictDup 0 2 3 5)
theorem t91849_ok : checkTreeNode 11 72 10 [1,9,7,6,4,0,5,3,0,2] [] [] t91849 = true := by
  decide +kernel
def t91848 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91848_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,5,3,0,2] [9] [] t91848 = true := by
  decide +kernel
def t91847 : CertTree := (.conflictDup 3 5 8 10)
theorem t91847_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,5,3,9,2] [] [] t91847 = true := by
  decide +kernel
def t91846 : CertTree := (.conflictDup 2 5 5 8)
theorem t91846_ok : checkTreeNode 11 72 10 [1,0,6,7,4,9,5,3,0,2] [] [] t91846 = true := by
  decide +kernel
def t91845 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e4483143188),(556,p 0x2a5250292722318a)] [])
theorem t91845_ok : checkTreeNode 11 72 10 [1,9,6,7,4,0,5,3,0,2] [] [] t91845 = true := by
  decide +kernel
def t91844 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91844_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,5,3,0,2] [9] [] t91844 = true := by
  decide +kernel
def t91843 : CertTree := (.branch false t131488 [(2,t131489),(3,t131490),(5,t131491)])
theorem t91843_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,5,3,9,2] [] [] t91843 = true := by
  dsimp only [t91843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131488_ok,t131489_ok,t131490_ok,t131491_ok]
  decide +kernel
def t91842 : CertTree := (.branch false t131484 [(2,t131485),(3,t131486),(8,t131487)])
theorem t91842_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,5,3,0,2] [] [] t91842 = true := by
  dsimp only [t91842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131484_ok,t131485_ok,t131486_ok,t131487_ok]
  decide +kernel
def t91841 : CertTree := (.branch false t131480 [(2,t131481),(5,t131482),(8,t131483)])
theorem t91841_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,5,3,0,2] [] [] t91841 = true := by
  dsimp only [t91841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131480_ok,t131481_ok,t131482_ok,t131483_ok]
  decide +kernel
def t91840 : CertTree := (.branch false t131476 [(3,t131477),(5,t131478),(8,t131479)])
theorem t91840_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,5,3,0,2] [] [] t91840 = true := by
  dsimp only [t91840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131476_ok,t131477_ok,t131478_ok,t131479_ok]
  decide +kernel
def t91839 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t91839_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,5,3,0,2] [9] [] t91839 = true := by
  decide +kernel
def t55612 : CertTree := (.advance 7 9 t91906)
theorem t55612_ok : checkTreeNode 11 72 9 [1,0,5,7,0,4,0,3,6,2] [] [] t55612 = true := by
  dsimp only [t55612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91906_ok]
  decide +kernel
def t55611 : CertTree := (.conflictDup 5 7 8 10)
theorem t55611_ok : checkTreeNode 11 72 9 [1,0,5,7,0,4,6,3,8,2] [] [] t55611 = true := by
  decide +kernel
def t55610 : CertTree := (.conflictDup 2 4 4 6)
theorem t55610_ok : checkTreeNode 11 72 9 [1,0,5,7,8,4,6,3,0,2] [] [] t55610 = true := by
  decide +kernel
def t55609 : CertTree := (.conflictDup 0 2 6 8)
theorem t55609_ok : checkTreeNode 11 72 9 [1,8,5,7,0,4,6,3,0,2] [] [] t55609 = true := by
  decide +kernel
def t55608 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t55608_ok : checkTreeNode 11 72 9 [1,0,5,7,0,4,6,3,0,2] [8] [] t55608 = true := by
  decide +kernel
def t55607 : CertTree := (.conflictDup 4 6 8 10)
theorem t55607_ok : checkTreeNode 11 72 9 [1,0,5,7,6,4,0,3,8,2] [] [] t55607 = true := by
  decide +kernel
def t55606 : CertTree := (.conflictDup 2 4 5 7)
theorem t55606_ok : checkTreeNode 11 72 9 [1,0,5,7,6,4,8,3,0,2] [] [] t55606 = true := by
  decide +kernel
def t55605 : CertTree := (.conflictDup 1 3 3 5)
theorem t55605_ok : checkTreeNode 11 72 9 [1,8,5,7,6,4,0,3,0,2] [] [] t55605 = true := by
  decide +kernel
def t55604 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55604_ok : checkTreeNode 11 72 9 [1,0,5,7,6,4,0,3,0,2] [8] [] t55604 = true := by
  decide +kernel
def t55603 : CertTree := (.branch false t91902 [(3,t91903),(6,t91904),(8,t91905)])
theorem t55603_ok : checkTreeNode 11 72 9 [1,7,5,0,6,4,0,3,0,2] [] [] t55603 = true := by
  dsimp only [t55603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91902_ok,t91903_ok,t91904_ok,t91905_ok]
  decide +kernel
def t55602 : CertTree := (.conflictDup 5 7 7 10)
theorem t55602_ok : checkTreeNode 11 72 9 [1,0,5,6,0,4,8,3,7,2] [] [] t55602 = true := by
  decide +kernel
def t55601 : CertTree := (.conflictDup 4 6 7 10)
theorem t55601_ok : checkTreeNode 11 72 9 [1,0,5,6,8,4,0,3,7,2] [] [] t55601 = true := by
  decide +kernel
def t55600 : CertTree := (.conflictDup 0 2 8 10)
theorem t55600_ok : checkTreeNode 11 72 9 [1,8,5,6,0,4,0,3,7,2] [] [] t55600 = true := by
  decide +kernel
def t55599 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55599_ok : checkTreeNode 11 72 9 [1,0,5,6,0,4,0,3,7,2] [8] [] t55599 = true := by
  decide +kernel
def t55598 : CertTree := (.branch false t91898 [(4,t91899),(6,t91900),(8,t91901)])
theorem t55598_ok : checkTreeNode 11 72 9 [1,7,5,6,0,4,0,3,0,2] [] [] t55598 = true := by
  dsimp only [t55598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91898_ok,t91899_ok,t91900_ok,t91901_ok]
  decide +kernel
def t55597 : CertTree := (.conflictDup 1 3 7 9)
theorem t55597_ok : checkTreeNode 11 72 9 [1,6,5,0,0,4,0,3,8,2] [] [] t55597 = true := by
  decide +kernel
def t55596 : CertTree := (.conflictDup 1 3 6 8)
theorem t55596_ok : checkTreeNode 11 72 9 [1,6,5,0,0,4,8,3,0,2] [] [] t55596 = true := by
  decide +kernel
def t55595 : CertTree := (.conflictDup 0 3 4 6)
theorem t55595_ok : checkTreeNode 11 72 9 [1,6,5,0,8,4,0,3,0,2] [] [] t55595 = true := by
  decide +kernel
def t55594 : CertTree := (.branch false t91894 [(4,t91895),(6,t91896),(8,t91897)])
theorem t55594_ok : checkTreeNode 11 72 9 [1,6,5,8,0,4,0,3,0,2] [] [] t55594 = true := by
  dsimp only [t55594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91894_ok,t91895_ok,t91896_ok,t91897_ok]
  decide +kernel
def t55593 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t55593_ok : checkTreeNode 11 72 9 [1,6,5,0,0,4,0,3,0,2] [8] [] t55593 = true := by
  decide +kernel
def t55592 : CertTree := (.conflictDup 5 7 7 10)
theorem t55592_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,8,3,7,2] [] [] t55592 = true := by
  decide +kernel
def t55591 : CertTree := (.conflictDup 4 6 7 10)
theorem t55591_ok : checkTreeNode 11 72 9 [1,5,0,0,8,4,0,3,7,2] [] [] t55591 = true := by
  decide +kernel
def t55590 : CertTree := (.advance 8 10 t91893)
theorem t55590_ok : checkTreeNode 11 72 9 [1,5,0,8,0,4,0,3,7,2] [] [] t55590 = true := by
  dsimp only [t55590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91893_ok]
  decide +kernel
def t55589 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t55589_ok : checkTreeNode 11 72 9 [1,5,8,0,0,4,0,3,7,2] [] [] t55589 = true := by
  decide +kernel
def t55588 : CertTree := (.dual 10000 [(1667,p 0x2239cc34b1c318818c2),(1666,p 0x1e39cc3491c318818c2),(1667,p 0x1ce7162108)] [])
theorem t55588_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,0,3,7,2] [8] [] t55588 = true := by
  decide +kernel
def t55587 : CertTree := (.conflictDup 6 8 8 10)
theorem t55587_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,7,3,8,2] [] [] t55587 = true := by
  decide +kernel
def t55586 : CertTree := (.branch false t91889 [(2,t91890),(3,t91891),(8,t91892)])
theorem t55586_ok : checkTreeNode 11 72 9 [1,5,0,0,8,4,7,3,0,2] [] [] t55586 = true := by
  dsimp only [t55586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91889_ok,t91890_ok,t91891_ok,t91892_ok]
  decide +kernel
def t55585 : CertTree := (.branch false t91885 [(2,t91886),(4,t91887),(8,t91888)])
theorem t55585_ok : checkTreeNode 11 72 9 [1,5,0,8,0,4,7,3,0,2] [] [] t55585 = true := by
  dsimp only [t55585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91885_ok,t91886_ok,t91887_ok,t91888_ok]
  decide +kernel
def t55584 : CertTree := (.conflictDup 0 3 5 8)
theorem t55584_ok : checkTreeNode 11 72 9 [1,5,8,0,0,4,7,3,0,2] [] [] t55584 = true := by
  decide +kernel
def t55583 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t55583_ok : checkTreeNode 11 72 9 [1,5,0,0,0,4,7,3,0,2] [8] [] t55583 = true := by
  decide +kernel
def t55582 : CertTree := (.conflictDup 4 6 7 9)
theorem t55582_ok : checkTreeNode 11 72 9 [1,5,0,0,7,4,0,3,8,2] [] [] t55582 = true := by
  decide +kernel
def t55581 : CertTree := (.conflictDup 4 6 6 8)
theorem t55581_ok : checkTreeNode 11 72 9 [1,5,0,0,7,4,8,3,0,2] [] [] t55581 = true := by
  decide +kernel
def t55580 : CertTree := (.branch false t91881 [(2,t91882),(6,t91883),(8,t91884)])
theorem t55580_ok : checkTreeNode 11 72 9 [1,5,0,8,7,4,0,3,0,2] [] [] t55580 = true := by
  dsimp only [t55580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91881_ok,t91882_ok,t91883_ok,t91884_ok]
  decide +kernel
def t55579 : CertTree := (.branch false t91877 [(3,t91878),(6,t91879),(8,t91880)])
theorem t55579_ok : checkTreeNode 11 72 9 [1,5,8,0,7,4,0,3,0,2] [] [] t55579 = true := by
  dsimp only [t55579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91877_ok,t91878_ok,t91879_ok,t91880_ok]
  decide +kernel
def t55578 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d24318818c2)] [])
theorem t55578_ok : checkTreeNode 11 72 9 [1,5,0,0,7,4,0,3,0,2] [8] [] t55578 = true := by
  decide +kernel
def t55577 : CertTree := (.branch false t91873 [(2,t91874),(4,t91875),(6,t91876)])
theorem t55577_ok : checkTreeNode 11 72 9 [1,5,0,7,0,4,0,3,8,2] [] [] t55577 = true := by
  dsimp only [t55577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91873_ok,t91874_ok,t91875_ok,t91876_ok]
  decide +kernel
def t55576 : CertTree := (.branch false t91869 [(2,t91870),(4,t91871),(8,t91872)])
theorem t55576_ok : checkTreeNode 11 72 9 [1,5,0,7,0,4,8,3,0,2] [] [] t55576 = true := by
  dsimp only [t55576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91869_ok,t91870_ok,t91871_ok,t91872_ok]
  decide +kernel
def t55575 : CertTree := (.branch false t91865 [(2,t91866),(6,t91867),(8,t91868)])
theorem t55575_ok : checkTreeNode 11 72 9 [1,5,0,7,8,4,0,3,0,2] [] [] t55575 = true := by
  dsimp only [t55575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91865_ok,t91866_ok,t91867_ok,t91868_ok]
  decide +kernel
def t55574 : CertTree := (.branch false t91861 [(4,t91862),(6,t91863),(8,t91864)])
theorem t55574_ok : checkTreeNode 11 72 9 [1,5,8,7,0,4,0,3,0,2] [] [] t55574 = true := by
  dsimp only [t55574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91861_ok,t91862_ok,t91863_ok,t91864_ok]
  decide +kernel
def t55573 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t55573_ok : checkTreeNode 11 72 9 [1,5,0,7,0,4,0,3,0,2] [8] [] t55573 = true := by
  decide +kernel
def t55572 : CertTree := (.conflictDup 0 3 7 10)
theorem t55572_ok : checkTreeNode 11 72 9 [1,5,7,0,0,4,0,3,8,2] [] [] t55572 = true := by
  decide +kernel
def t55571 : CertTree := (.conflictDup 1 3 5 7)
theorem t55571_ok : checkTreeNode 11 72 9 [1,5,7,0,0,4,8,3,0,2] [] [] t55571 = true := by
  decide +kernel
def t55570 : CertTree := (.conflictDup 1 3 4 6)
theorem t55570_ok : checkTreeNode 11 72 9 [1,5,7,0,8,4,0,3,0,2] [] [] t55570 = true := by
  decide +kernel
def t55569 : CertTree := (.branch false t91857 [(4,t91858),(6,t91859),(8,t91860)])
theorem t55569_ok : checkTreeNode 11 72 9 [1,5,7,8,0,4,0,3,0,2] [] [] t55569 = true := by
  dsimp only [t55569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91857_ok,t91858_ok,t91859_ok,t91860_ok]
  decide +kernel
def t55568 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t55568_ok : checkTreeNode 11 72 9 [1,5,7,0,0,4,0,3,0,2] [8] [] t55568 = true := by
  decide +kernel
def t55567 : CertTree := (.branch false t91852 [(1,t91853),(3,t91854),(5,t91855),(6,t91856)])
theorem t55567_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,0,3,5,2] [] [] t55567 = true := by
  dsimp only [t55567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91852_ok,t91853_ok,t91854_ok,t91855_ok,t91856_ok]
  decide +kernel
def t55566 : CertTree := (.branch false t91848 [(1,t91849),(5,t91850),(8,t91851)])
theorem t55566_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,5,3,0,2] [] [] t55566 = true := by
  dsimp only [t55566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91848_ok,t91849_ok,t91850_ok,t91851_ok]
  decide +kernel
def t55565 : CertTree := (.branch false t91844 [(1,t91845),(5,t91846),(8,t91847)])
theorem t55565_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,5,3,0,2] [] [] t55565 = true := by
  dsimp only [t55565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91844_ok,t91845_ok,t91846_ok,t91847_ok]
  decide +kernel
def t55564 : CertTree := (.branch false t91839 [(2,t91840),(3,t91841),(5,t91842),(8,t91843)])
theorem t55564_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,5,3,0,2] [] [] t55564 = true := by
  dsimp only [t55564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91839_ok,t91840_ok,t91841_ok,t91842_ok,t91843_ok]
  decide +kernel
def t28740 : CertTree := (.conflictDup 5 7 7 10)
theorem t28740_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,7,3,6,2] [] [] t28740 = true := by
  decide +kernel
def t28739 : CertTree := (.conflictDup 4 6 7 10)
theorem t28739_ok : checkTreeNode 11 72 8 [1,0,5,0,7,4,0,3,6,2] [] [] t28739 = true := by
  decide +kernel
def t28738 : CertTree := (.advance 8 10 t55612)
theorem t28738_ok : checkTreeNode 11 72 8 [1,0,5,7,0,4,0,3,6,2] [] [] t28738 = true := by
  dsimp only [t28738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55612_ok]
  decide +kernel
def t28737 : CertTree := (.conflictDup 0 2 8 10)
theorem t28737_ok : checkTreeNode 11 72 8 [1,7,5,0,0,4,0,3,6,2] [] [] t28737 = true := by
  decide +kernel
def t28736 : CertTree := (.dual 10 [(1,p 0x2a49cc3cd1883122082),(1,p 0x1e39cc34910830e1882)] [])
theorem t28736_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,0,3,6,2] [7] [] t28736 = true := by
  decide +kernel
def t28735 : CertTree := (.conflictDup 6 8 8 10)
theorem t28735_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,6,3,7,2] [] [] t28735 = true := by
  decide +kernel
def t28734 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28734_ok : checkTreeNode 11 72 8 [1,0,5,0,7,4,6,3,0,2] [] [] t28734 = true := by
  decide +kernel
def t28733 : CertTree := (.branch false t55608 [(1,t55609),(4,t55610),(8,t55611)])
theorem t28733_ok : checkTreeNode 11 72 8 [1,0,5,7,0,4,6,3,0,2] [] [] t28733 = true := by
  dsimp only [t28733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55608_ok,t55609_ok,t55610_ok,t55611_ok]
  decide +kernel
def t28732 : CertTree := (.conflictDup 0 3 5 8)
theorem t28732_ok : checkTreeNode 11 72 8 [1,7,5,0,0,4,6,3,0,2] [] [] t28732 = true := by
  decide +kernel
def t28731 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28731_ok : checkTreeNode 11 72 8 [1,0,5,0,0,4,6,3,0,2] [7] [] t28731 = true := by
  decide +kernel
def t28730 : CertTree := (.conflictDup 4 6 7 9)
theorem t28730_ok : checkTreeNode 11 72 8 [1,0,5,0,6,4,0,3,7,2] [] [] t28730 = true := by
  decide +kernel
def t28729 : CertTree := (.conflictDup 4 6 6 8)
theorem t28729_ok : checkTreeNode 11 72 8 [1,0,5,0,6,4,7,3,0,2] [] [] t28729 = true := by
  decide +kernel
def t28728 : CertTree := (.branch false t55604 [(1,t55605),(6,t55606),(8,t55607)])
theorem t28728_ok : checkTreeNode 11 72 8 [1,0,5,7,6,4,0,3,0,2] [] [] t28728 = true := by
  dsimp only [t28728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55604_ok,t55605_ok,t55606_ok,t55607_ok]
  decide +kernel
def t28727 : CertTree := (.advance 0 2 t55603)
theorem t28727_ok : checkTreeNode 11 72 8 [1,7,5,0,6,4,0,3,0,2] [] [] t28727 = true := by
  dsimp only [t28727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55603_ok]
  decide +kernel
def t28726 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t28726_ok : checkTreeNode 11 72 8 [1,0,5,0,6,4,0,3,0,2] [7] [] t28726 = true := by
  decide +kernel
def t28725 : CertTree := (.branch false t55599 [(1,t55600),(4,t55601),(6,t55602)])
theorem t28725_ok : checkTreeNode 11 72 8 [1,0,5,6,0,4,0,3,7,2] [] [] t28725 = true := by
  dsimp only [t28725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55599_ok,t55600_ok,t55601_ok,t55602_ok]
  decide +kernel
def t28724 : CertTree := (.conflictDup 2 4 5 7)
theorem t28724_ok : checkTreeNode 11 72 8 [1,0,5,6,0,4,7,3,0,2] [] [] t28724 = true := by
  decide +kernel
def t28723 : CertTree := (.conflictDup 2 4 4 6)
theorem t28723_ok : checkTreeNode 11 72 8 [1,0,5,6,7,4,0,3,0,2] [] [] t28723 = true := by
  decide +kernel
def t28722 : CertTree := (.advance 0 2 t55598)
theorem t28722_ok : checkTreeNode 11 72 8 [1,7,5,6,0,4,0,3,0,2] [] [] t28722 = true := by
  dsimp only [t28722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55598_ok]
  decide +kernel
def t28721 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28721_ok : checkTreeNode 11 72 8 [1,0,5,6,0,4,0,3,0,2] [7] [] t28721 = true := by
  decide +kernel
def t28720 : CertTree := (.branch false t55593 [(3,t55594),(4,t55595),(6,t55596),(8,t55597)])
theorem t28720_ok : checkTreeNode 11 72 8 [1,6,5,0,0,4,0,3,0,2] [] [] t28720 = true := by
  dsimp only [t28720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55593_ok,t55594_ok,t55595_ok,t55596_ok,t55597_ok]
  decide +kernel
def t28719 : CertTree := (.branch false t55588 [(2,t55589),(3,t55590),(4,t55591),(6,t55592)])
theorem t28719_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,0,3,7,2] [] [] t28719 = true := by
  dsimp only [t28719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55588_ok,t55589_ok,t55590_ok,t55591_ok,t55592_ok]
  decide +kernel
def t28718 : CertTree := (.branch false t55583 [(2,t55584),(3,t55585),(4,t55586),(8,t55587)])
theorem t28718_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,7,3,0,2] [] [] t28718 = true := by
  dsimp only [t28718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55583_ok,t55584_ok,t55585_ok,t55586_ok,t55587_ok]
  decide +kernel
def t28717 : CertTree := (.branch false t55578 [(2,t55579),(3,t55580),(6,t55581),(8,t55582)])
theorem t28717_ok : checkTreeNode 11 72 8 [1,5,0,0,7,4,0,3,0,2] [] [] t28717 = true := by
  dsimp only [t28717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55578_ok,t55579_ok,t55580_ok,t55581_ok,t55582_ok]
  decide +kernel
def t28716 : CertTree := (.branch false t55573 [(2,t55574),(4,t55575),(6,t55576),(8,t55577)])
theorem t28716_ok : checkTreeNode 11 72 8 [1,5,0,7,0,4,0,3,0,2] [] [] t28716 = true := by
  dsimp only [t28716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55573_ok,t55574_ok,t55575_ok,t55576_ok,t55577_ok]
  decide +kernel
def t28715 : CertTree := (.branch false t55568 [(3,t55569),(4,t55570),(6,t55571),(8,t55572)])
theorem t28715_ok : checkTreeNode 11 72 8 [1,5,7,0,0,4,0,3,0,2] [] [] t28715 = true := by
  dsimp only [t28715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55568_ok,t55569_ok,t55570_ok,t55571_ok,t55572_ok]
  decide +kernel
def t28714 : CertTree := (.dual 4 [(1,p 0x1529282241cc34d24318818c2)] [])
theorem t28714_ok : checkTreeNode 11 72 8 [1,5,0,0,0,4,0,3,0,2] [7] [] t28714 = true := by
  decide +kernel
def t28713 : CertTree := (.advance 7 9 t55567)
theorem t28713_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,3,5,2] [] [] t28713 = true := by
  dsimp only [t28713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55567_ok]
  decide +kernel
def t28712 : CertTree := (.conflictDup 3 5 7 9)
theorem t28712_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,5,3,7,2] [] [] t28712 = true := by
  decide +kernel
def t28711 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t28711_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,5,3,0,2] [] [] t28711 = true := by
  decide +kernel
def t28710 : CertTree := (.advance 6 8 t55566)
theorem t28710_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,5,3,0,2] [] [] t28710 = true := by
  dsimp only [t28710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55566_ok]
  decide +kernel
def t28709 : CertTree := (.conflictDup 0 2 6 8)
theorem t28709_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,5,3,0,2] [] [] t28709 = true := by
  decide +kernel
def t28708 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t28708_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,5,3,0,2] [7] [] t28708 = true := by
  decide +kernel
def t28707 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t28707_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,5,3,7,2] [] [] t28707 = true := by
  decide +kernel
def t28706 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28706_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,5,3,0,2] [] [] t28706 = true := by
  decide +kernel
def t28705 : CertTree := (.advance 6 8 t55565)
theorem t28705_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,5,3,0,2] [] [] t28705 = true := by
  dsimp only [t28705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55565_ok]
  decide +kernel
def t28704 : CertTree := (.conflictDup 0 2 6 8)
theorem t28704_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,5,3,0,2] [] [] t28704 = true := by
  decide +kernel
def t28703 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28703_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,5,3,0,2] [7] [] t28703 = true := by
  decide +kernel
def t28702 : CertTree := (.advance 6 8 t55564)
theorem t28702_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,5,3,0,2] [] [] t28702 = true := by
  dsimp only [t28702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55564_ok]
  decide +kernel
def t11992 : CertTree := (.branch false t28736 [(1,t28737),(3,t28738),(4,t28739),(6,t28740)])
theorem t11992_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,0,3,6,2] [] [] t11992 = true := by
  dsimp only [t11992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28736_ok,t28737_ok,t28738_ok,t28739_ok,t28740_ok]
  decide +kernel
def t11991 : CertTree := (.branch false t28731 [(1,t28732),(3,t28733),(4,t28734),(8,t28735)])
theorem t11991_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,6,3,0,2] [] [] t11991 = true := by
  dsimp only [t11991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28731_ok,t28732_ok,t28733_ok,t28734_ok,t28735_ok]
  decide +kernel
def t11990 : CertTree := (.branch false t28726 [(1,t28727),(3,t28728),(6,t28729),(8,t28730)])
theorem t11990_ok : checkTreeNode 11 72 7 [1,0,5,0,6,4,0,3,0,2] [] [] t11990 = true := by
  dsimp only [t11990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28726_ok,t28727_ok,t28728_ok,t28729_ok,t28730_ok]
  decide +kernel
def t11989 : CertTree := (.branch false t28721 [(1,t28722),(4,t28723),(6,t28724),(8,t28725)])
theorem t11989_ok : checkTreeNode 11 72 7 [1,0,5,6,0,4,0,3,0,2] [] [] t11989 = true := by
  dsimp only [t11989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28721_ok,t28722_ok,t28723_ok,t28724_ok,t28725_ok]
  decide +kernel
def t11988 : CertTree := (.advance 0 2 t28720)
theorem t11988_ok : checkTreeNode 11 72 7 [1,6,5,0,0,4,0,3,0,2] [] [] t11988 = true := by
  dsimp only [t11988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28720_ok]
  decide +kernel
def t11987 : CertTree := (.dual 16 [(2,p 0x1529282a41cc3cd1483122082),(1,p 0x54a4a078e730d14840e1882)] [])
theorem t11987_ok : checkTreeNode 11 72 7 [1,0,5,0,0,4,0,3,0,2] [6] [] t11987 = true := by
  decide +kernel
def t11986 : CertTree := (.branch false t28714 [(2,t28715),(3,t28716),(4,t28717),(6,t28718),(8,t28719)])
theorem t11986_ok : checkTreeNode 11 72 7 [1,5,0,0,0,4,0,3,0,2] [] [] t11986 = true := by
  dsimp only [t11986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28714_ok,t28715_ok,t28716_ok,t28717_ok,t28718_ok,t28719_ok]
  decide +kernel
def t11985 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(1666,p 0x18c61638a1082)] [])
theorem t11985_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,6,3,5,2] [] [] t11985 = true := by
  decide +kernel
def t11984 : CertTree := (.conflictDup 4 6 7 10)
theorem t11984_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,0,3,5,2] [] [] t11984 = true := by
  decide +kernel
def t11983 : CertTree := (.conflictDup 3 5 7 10)
theorem t11983_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,0,3,5,2] [] [] t11983 = true := by
  decide +kernel
def t11982 : CertTree := (.advance 8 10 t28713)
theorem t11982_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,0,3,5,2] [] [] t11982 = true := by
  dsimp only [t11982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28713_ok]
  decide +kernel
def t11981 : CertTree := (.conflictDup 0 2 8 10)
theorem t11981_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,0,3,5,2] [] [] t11981 = true := by
  decide +kernel
def t11980 : CertTree := (.dual 10002 [(313,p 0x54f1cc51a5922082),(625,p 0x54f1cc51a58e1882),(625,p 0x44f1cc51a48e1882),(312,p 0x44f18c51648e1882),(312,p 0x3cd18c51638a1082),(626,p 0xf18c61238a1082)] [])
theorem t11980_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,3,5,2] [6] [] t11980 = true := by
  decide +kernel
def t11979 : CertTree := (.conflictDup 6 8 8 10)
theorem t11979_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,5,3,6,2] [] [] t11979 = true := by
  decide +kernel
def t11978 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11978_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,5,3,0,2] [] [] t11978 = true := by
  decide +kernel
def t11977 : CertTree := (.branch false t28708 [(1,t28709),(2,t28710),(5,t28711),(8,t28712)])
theorem t11977_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,5,3,0,2] [] [] t11977 = true := by
  dsimp only [t11977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28708_ok,t28709_ok,t28710_ok,t28711_ok,t28712_ok]
  decide +kernel
def t11976 : CertTree := (.branch false t28703 [(1,t28704),(3,t28705),(5,t28706),(8,t28707)])
theorem t11976_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,5,3,0,2] [] [] t11976 = true := by
  dsimp only [t11976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28703_ok,t28704_ok,t28705_ok,t28706_ok,t28707_ok]
  decide +kernel
def t11975 : CertTree := (.advance 0 2 t28702)
theorem t11975_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,5,3,0,2] [] [] t11975 = true := by
  dsimp only [t11975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28702_ok]
  decide +kernel
def t11974 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t11974_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,5,3,0,2] [6] [] t11974 = true := by
  decide +kernel
def t3777 : CertTree := (.branch false t11987 [(1,t11988),(3,t11989),(4,t11990),(6,t11991),(8,t11992)])
theorem t3777_ok : checkTreeNode 11 72 6 [1,0,5,0,0,4,0,3,0,2] [] [] t3777 = true := by
  dsimp only [t3777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11987_ok,t11988_ok,t11989_ok,t11990_ok,t11991_ok,t11992_ok]
  decide +kernel
def t3776 : CertTree := (.advance 0 2 t11986)
theorem t3776_ok : checkTreeNode 11 72 6 [1,5,0,0,0,4,0,3,0,2] [] [] t3776 = true := by
  dsimp only [t3776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11986_ok]
  decide +kernel
def t3775 : CertTree := (.dual 4 [(1,p 0x2a525044839869a48e1882)] [])
theorem t3775_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,0,3,0,2] [5] [] t3775 = true := by
  decide +kernel
def t3774 : CertTree := (.branch false t11980 [(1,t11981),(2,t11982),(3,t11983),(5,t11984),(6,t11985)])
theorem t3774_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,0,3,5,2] [] [] t3774 = true := by
  dsimp only [t3774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11980_ok,t11981_ok,t11982_ok,t11983_ok,t11984_ok,t11985_ok]
  decide +kernel
def t3773 : CertTree := (.branch false t11974 [(1,t11975),(2,t11976),(3,t11977),(5,t11978),(8,t11979)])
theorem t3773_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,5,3,0,2] [] [] t3773 = true := by
  dsimp only [t3773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11974_ok,t11975_ok,t11976_ok,t11977_ok,t11978_ok,t11979_ok]
  decide +kernel
end Pure11L72
