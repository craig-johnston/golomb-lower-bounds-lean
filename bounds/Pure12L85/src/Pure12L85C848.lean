import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211079 : CertTree := (.conflictDup 1 3 7 10)
theorem t211079_ok : checkTreeNode 12 85 18 [1,7,17,4,9,6,12,10,11,3,2] [] [] t211079 = true := by
  decide +kernel
def t211078 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211078_ok : checkTreeNode 12 85 18 [1,7,0,4,9,6,12,10,11,3,2] [17] [] t211078 = true := by
  decide +kernel
def t210761 : CertTree := (.branch false t211078 [(2,t211079)])
theorem t210761_ok : checkTreeNode 12 85 17 [1,7,0,4,9,6,12,10,11,3,2] [] [] t210761 = true := by
  dsimp only [t210761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211078_ok,t211079_ok]
  decide +kernel
def t209829 : CertTree := (.advance 8 11 t210761)
theorem t209829_ok : checkTreeNode 12 85 16 [1,7,0,4,9,6,12,10,11,3,2] [] [] t209829 = true := by
  dsimp only [t209829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210761_ok]
  decide +kernel
def t206532 : CertTree := (.advance 4 6 t209829)
theorem t206532_ok : checkTreeNode 12 85 15 [1,7,0,4,9,6,12,10,11,3,2] [] [] t206532 = true := by
  dsimp only [t206532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209829_ok]
  decide +kernel
def t206110 : CertTree := (.conflictDup 5 8 8 11)
theorem t206110_ok : checkTreeNode 12 85 15 [1,8,0,11,5,7,10,3,14,4,2] [] [] t206110 = true := by
  decide +kernel
def t206109 : CertTree := (.conflictDup 2 4 4 8)
theorem t206109_ok : checkTreeNode 12 85 15 [1,8,14,11,5,7,10,3,0,4,2] [] [] t206109 = true := by
  decide +kernel
def t206108 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206108_ok : checkTreeNode 12 85 15 [1,8,0,11,5,7,10,3,0,4,2] [14] [] t206108 = true := by
  decide +kernel
def t206107 : CertTree := (.conflictDup 3 6 7 11)
theorem t206107_ok : checkTreeNode 12 85 15 [1,8,0,7,5,11,10,3,14,4,2] [] [] t206107 = true := by
  decide +kernel
def t206106 : CertTree := (.conflictDup 2 4 5 7)
theorem t206106_ok : checkTreeNode 12 85 15 [1,8,14,7,5,11,10,3,0,4,2] [] [] t206106 = true := by
  decide +kernel
def t206105 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206105_ok : checkTreeNode 12 85 15 [1,8,0,7,5,11,10,3,0,4,2] [14] [] t206105 = true := by
  decide +kernel
def t206104 : CertTree := (.conflictDup 0 3 8 11)
theorem t206104_ok : checkTreeNode 12 85 15 [1,8,11,7,5,0,10,3,14,4,2] [] [] t206104 = true := by
  decide +kernel
def t206103 : CertTree := (.conflictDup 0 4 5 8)
theorem t206103_ok : checkTreeNode 12 85 15 [1,8,11,7,5,14,10,3,0,4,2] [] [] t206103 = true := by
  decide +kernel
def t206102 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206102_ok : checkTreeNode 12 85 15 [1,8,11,7,5,0,10,3,0,4,2] [14] [] t206102 = true := by
  decide +kernel
def t197223 : CertTree := (.conflictDup 4 6 7 9)
theorem t197223_ok : checkTreeNode 12 85 14 [1,7,0,4,13,6,11,10,9,3,2] [] [] t197223 = true := by
  decide +kernel
def t197222 : CertTree := (.conflictDup 1 4 7 11)
theorem t197222_ok : checkTreeNode 12 85 14 [1,7,13,4,0,6,11,10,9,3,2] [] [] t197222 = true := by
  decide +kernel
def t197221 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197221_ok : checkTreeNode 12 85 14 [1,7,0,4,0,6,11,10,9,3,2] [13] [] t197221 = true := by
  decide +kernel
def t197220 : CertTree := (.conflictDup 5 7 7 9)
theorem t197220_ok : checkTreeNode 12 85 14 [1,7,0,4,11,6,13,10,9,3,2] [] [] t197220 = true := by
  decide +kernel
def t197219 : CertTree := (.conflictDup 1 4 7 11)
theorem t197219_ok : checkTreeNode 12 85 14 [1,7,13,4,11,6,0,10,9,3,2] [] [] t197219 = true := by
  decide +kernel
def t197218 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197218_ok : checkTreeNode 12 85 14 [1,7,0,4,11,6,0,10,9,3,2] [13] [] t197218 = true := by
  decide +kernel
def t197217 : CertTree := (.conflictDup 3 6 7 10)
theorem t197217_ok : checkTreeNode 12 85 14 [1,7,0,4,13,6,10,11,9,3,2] [] [] t197217 = true := by
  decide +kernel
def t197216 : CertTree := (.conflictDup 0 4 7 11)
theorem t197216_ok : checkTreeNode 12 85 14 [1,7,13,4,0,6,10,11,9,3,2] [] [] t197216 = true := by
  decide +kernel
def t197215 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197215_ok : checkTreeNode 12 85 14 [1,7,0,4,0,6,10,11,9,3,2] [13] [] t197215 = true := by
  decide +kernel
def t197214 : CertTree := (.conflictDup 4 7 7 11)
theorem t197214_ok : checkTreeNode 12 85 14 [1,7,0,4,11,6,10,13,9,3,2] [] [] t197214 = true := by
  decide +kernel
def t197213 : CertTree := (.conflictDup 2 4 4 6)
theorem t197213_ok : checkTreeNode 12 85 14 [1,7,13,4,11,6,10,0,9,3,2] [] [] t197213 = true := by
  decide +kernel
def t197212 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197212_ok : checkTreeNode 12 85 14 [1,7,0,4,11,6,10,0,9,3,2] [13] [] t197212 = true := by
  decide +kernel
def t197211 : CertTree := (.conflictDup 1 4 7 9)
theorem t197211_ok : checkTreeNode 12 85 14 [1,7,11,4,0,6,10,13,9,3,2] [] [] t197211 = true := by
  decide +kernel
def t197210 : CertTree := (.conflictDup 0 3 4 6)
theorem t197210_ok : checkTreeNode 12 85 14 [1,7,11,4,13,6,10,0,9,3,2] [] [] t197210 = true := by
  decide +kernel
def t197209 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t197209_ok : checkTreeNode 12 85 14 [1,7,11,4,0,6,10,0,9,3,2] [13] [] t197209 = true := by
  decide +kernel
def t197208 : CertTree := (.advance 8 10 t206532)
theorem t197208_ok : checkTreeNode 12 85 14 [1,7,0,4,9,6,12,10,11,3,2] [] [] t197208 = true := by
  dsimp only [t197208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206532_ok]
  decide +kernel
def t196628 : CertTree := (.conflictDup 3 5 8 10)
theorem t196628_ok : checkTreeNode 12 85 14 [1,8,0,12,5,11,7,3,13,4,2] [] [] t196628 = true := by
  decide +kernel
def t196627 : CertTree := (.conflictDup 1 3 5 8)
theorem t196627_ok : checkTreeNode 12 85 14 [1,8,13,12,5,11,7,3,0,4,2] [] [] t196627 = true := by
  decide +kernel
def t196626 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196626_ok : checkTreeNode 12 85 14 [1,8,0,12,5,11,7,3,0,4,2] [13] [] t196626 = true := by
  decide +kernel
def t196625 : CertTree := (.conflictDup 5 7 8 11)
theorem t196625_ok : checkTreeNode 12 85 14 [1,8,0,11,5,12,7,3,13,4,2] [] [] t196625 = true := by
  decide +kernel
def t196624 : CertTree := (.conflictDup 0 3 5 8)
theorem t196624_ok : checkTreeNode 12 85 14 [1,8,13,11,5,12,7,3,0,4,2] [] [] t196624 = true := by
  decide +kernel
def t196623 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196623_ok : checkTreeNode 12 85 14 [1,8,0,11,5,12,7,3,0,4,2] [13] [] t196623 = true := by
  decide +kernel
def t196622 : CertTree := (.conflictDup 1 3 7 10)
theorem t196622_ok : checkTreeNode 12 85 14 [1,8,12,11,5,0,7,3,13,4,2] [] [] t196622 = true := by
  decide +kernel
def t196621 : CertTree := (.conflictDup 2 4 5 8)
theorem t196621_ok : checkTreeNode 12 85 14 [1,8,12,11,5,13,7,3,0,4,2] [] [] t196621 = true := by
  decide +kernel
def t196620 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196620_ok : checkTreeNode 12 85 14 [1,8,12,11,5,0,7,3,0,4,2] [13] [] t196620 = true := by
  decide +kernel
def t196619 : CertTree := (.conflictDup 1 3 8 11)
theorem t196619_ok : checkTreeNode 12 85 14 [1,8,11,12,5,0,7,3,13,4,2] [] [] t196619 = true := by
  decide +kernel
def t196618 : CertTree := (.conflictDup 2 4 5 8)
theorem t196618_ok : checkTreeNode 12 85 14 [1,8,11,12,5,13,7,3,0,4,2] [] [] t196618 = true := by
  decide +kernel
def t196617 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196617_ok : checkTreeNode 12 85 14 [1,8,11,12,5,0,7,3,0,4,2] [13] [] t196617 = true := by
  decide +kernel
def t196616 : CertTree := (.conflictDup 2 4 8 11)
theorem t196616_ok : checkTreeNode 12 85 14 [1,9,8,11,5,7,0,3,13,4,2] [] [] t196616 = true := by
  decide +kernel
def t196615 : CertTree := (.conflictDup 3 5 6 8)
theorem t196615_ok : checkTreeNode 12 85 14 [1,9,8,11,5,7,13,3,0,4,2] [] [] t196615 = true := by
  decide +kernel
def t196614 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196614_ok : checkTreeNode 12 85 14 [1,9,8,11,5,7,0,3,0,4,2] [13] [] t196614 = true := by
  decide +kernel
def t196613 : CertTree := (.branch false t206108 [(2,t206109),(8,t206110)])
theorem t196613_ok : checkTreeNode 12 85 14 [1,8,0,11,5,7,10,3,0,4,2] [] [] t196613 = true := by
  dsimp only [t196613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206108_ok,t206109_ok,t206110_ok]
  decide +kernel
def t196612 : CertTree := (.conflictDup 3 6 7 11)
theorem t196612_ok : checkTreeNode 12 85 14 [1,8,0,10,5,7,11,3,13,4,2] [] [] t196612 = true := by
  decide +kernel
def t196611 : CertTree := (.conflictDup 1 3 5 8)
theorem t196611_ok : checkTreeNode 12 85 14 [1,8,13,10,5,7,11,3,0,4,2] [] [] t196611 = true := by
  decide +kernel
def t196610 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196610_ok : checkTreeNode 12 85 14 [1,8,0,10,5,7,11,3,0,4,2] [13] [] t196610 = true := by
  decide +kernel
def t196609 : CertTree := (.conflictDup 1 3 8 11)
theorem t196609_ok : checkTreeNode 12 85 14 [1,8,11,10,5,7,0,3,13,4,2] [] [] t196609 = true := by
  decide +kernel
def t196608 : CertTree := (.conflictDup 0 3 5 7)
theorem t196608_ok : checkTreeNode 12 85 14 [1,8,11,10,5,7,13,3,0,4,2] [] [] t196608 = true := by
  decide +kernel
def t196607 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196607_ok : checkTreeNode 12 85 14 [1,8,11,10,5,7,0,3,0,4,2] [13] [] t196607 = true := by
  decide +kernel
def t196606 : CertTree := (.conflictDup 0 3 8 11)
theorem t196606_ok : checkTreeNode 12 85 14 [1,8,10,11,5,7,0,3,13,4,2] [] [] t196606 = true := by
  decide +kernel
def t196605 : CertTree := (.conflictDup 3 5 6 8)
theorem t196605_ok : checkTreeNode 12 85 14 [1,8,10,11,5,7,13,3,0,4,2] [] [] t196605 = true := by
  decide +kernel
def t196604 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196604_ok : checkTreeNode 12 85 14 [1,8,10,11,5,7,0,3,0,4,2] [13] [] t196604 = true := by
  decide +kernel
def t196603 : CertTree := (.branch false t206105 [(2,t206106),(8,t206107)])
theorem t196603_ok : checkTreeNode 12 85 14 [1,8,0,7,5,11,10,3,0,4,2] [] [] t196603 = true := by
  dsimp only [t196603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206105_ok,t206106_ok,t206107_ok]
  decide +kernel
def t196602 : CertTree := (.branch false t206102 [(5,t206103),(8,t206104)])
theorem t196602_ok : checkTreeNode 12 85 14 [1,8,11,7,5,0,10,3,0,4,2] [] [] t196602 = true := by
  dsimp only [t196602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206102_ok,t206103_ok,t206104_ok]
  decide +kernel
def t196601 : CertTree := (.conflictDup 3 6 7 11)
theorem t196601_ok : checkTreeNode 12 85 14 [1,8,0,7,5,10,11,3,13,4,2] [] [] t196601 = true := by
  decide +kernel
def t196600 : CertTree := (.conflictDup 1 3 5 7)
theorem t196600_ok : checkTreeNode 12 85 14 [1,8,13,7,5,10,11,3,0,4,2] [] [] t196600 = true := by
  decide +kernel
def t196599 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196599_ok : checkTreeNode 12 85 14 [1,8,0,7,5,10,11,3,0,4,2] [13] [] t196599 = true := by
  decide +kernel
def t196598 : CertTree := (.conflictDup 1 3 8 11)
theorem t196598_ok : checkTreeNode 12 85 14 [1,8,11,7,5,10,0,3,13,4,2] [] [] t196598 = true := by
  decide +kernel
def t196597 : CertTree := (.conflictDup 1 4 5 8)
theorem t196597_ok : checkTreeNode 12 85 14 [1,8,11,7,5,10,13,3,0,4,2] [] [] t196597 = true := by
  decide +kernel
def t196596 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196596_ok : checkTreeNode 12 85 14 [1,8,11,7,5,10,0,3,0,4,2] [13] [] t196596 = true := by
  decide +kernel
def t196595 : CertTree := (.conflictDup 0 3 8 11)
theorem t196595_ok : checkTreeNode 12 85 14 [1,8,10,7,5,0,11,3,13,4,2] [] [] t196595 = true := by
  decide +kernel
def t196594 : CertTree := (.conflictDup 1 3 4 6)
theorem t196594_ok : checkTreeNode 12 85 14 [1,8,10,7,5,13,11,3,0,4,2] [] [] t196594 = true := by
  decide +kernel
def t196593 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196593_ok : checkTreeNode 12 85 14 [1,8,10,7,5,0,11,3,0,4,2] [13] [] t196593 = true := by
  decide +kernel
def t177330 : CertTree := (.branch false t197221 [(2,t197222),(4,t197223)])
theorem t177330_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,11,10,9,3,2] [] [] t177330 = true := by
  dsimp only [t177330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197221_ok,t197222_ok,t197223_ok]
  decide +kernel
def t177329 : CertTree := (.branch false t197218 [(2,t197219),(6,t197220)])
theorem t177329_ok : checkTreeNode 12 85 13 [1,7,0,4,11,6,0,10,9,3,2] [] [] t177329 = true := by
  dsimp only [t177329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197218_ok,t197219_ok,t197220_ok]
  decide +kernel
def t177328 : CertTree := (.branch false t197215 [(2,t197216),(4,t197217)])
theorem t177328_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,10,11,9,3,2] [] [] t177328 = true := by
  dsimp only [t177328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197215_ok,t197216_ok,t197217_ok]
  decide +kernel
def t177327 : CertTree := (.branch false t197212 [(2,t197213),(7,t197214)])
theorem t177327_ok : checkTreeNode 12 85 13 [1,7,0,4,11,6,10,0,9,3,2] [] [] t177327 = true := by
  dsimp only [t177327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197212_ok,t197213_ok,t197214_ok]
  decide +kernel
def t177326 : CertTree := (.branch false t197209 [(4,t197210),(7,t197211)])
theorem t177326_ok : checkTreeNode 12 85 13 [1,7,11,4,0,6,10,0,9,3,2] [] [] t177326 = true := by
  dsimp only [t177326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197209_ok,t197210_ok,t197211_ok]
  decide +kernel
def t177325 : CertTree := (.conflictDup 3 6 7 10)
theorem t177325_ok : checkTreeNode 12 85 13 [1,7,0,4,12,6,11,9,10,3,2] [] [] t177325 = true := by
  decide +kernel
def t177324 : CertTree := (.conflictDup 0 4 7 11)
theorem t177324_ok : checkTreeNode 12 85 13 [1,7,12,4,0,6,11,9,10,3,2] [] [] t177324 = true := by
  decide +kernel
def t177323 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177323_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,11,9,10,3,2] [12] [] t177323 = true := by
  decide +kernel
def t177322 : CertTree := (.conflictDup 4 6 8 11)
theorem t177322_ok : checkTreeNode 12 85 13 [1,7,0,4,11,6,10,9,12,3,2] [] [] t177322 = true := by
  decide +kernel
def t177321 : CertTree := (.conflictDup 1 3 6 8)
theorem t177321_ok : checkTreeNode 12 85 13 [1,7,12,4,11,6,10,9,0,3,2] [] [] t177321 = true := by
  decide +kernel
def t177320 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177320_ok : checkTreeNode 12 85 13 [1,7,0,4,11,6,10,9,0,3,2] [12] [] t177320 = true := by
  decide +kernel
def t177319 : CertTree := (.conflictDup 3 5 8 11)
theorem t177319_ok : checkTreeNode 12 85 13 [1,7,0,4,12,6,9,10,11,3,2] [] [] t177319 = true := by
  decide +kernel
def t177318 : CertTree := (.conflictDup 2 4 8 11)
theorem t177318_ok : checkTreeNode 12 85 13 [1,7,12,4,0,6,9,10,11,3,2] [] [] t177318 = true := by
  decide +kernel
def t177317 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177317_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,9,10,11,3,2] [12] [] t177317 = true := by
  decide +kernel
def t177316 : CertTree := (.conflictDup 1 3 8 11)
theorem t177316_ok : checkTreeNode 12 85 13 [1,7,10,4,0,6,9,11,12,3,2] [] [] t177316 = true := by
  decide +kernel
def t177315 : CertTree := (.conflictDup 2 5 5 8)
theorem t177315_ok : checkTreeNode 12 85 13 [1,7,10,4,12,6,9,11,0,3,2] [] [] t177315 = true := by
  decide +kernel
def t177314 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t177314_ok : checkTreeNode 12 85 13 [1,7,10,4,0,6,9,11,0,3,2] [12] [] t177314 = true := by
  decide +kernel
def t177313 : CertTree := (.advance 3 5 t197208)
theorem t177313_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,12,10,11,3,2] [] [] t177313 = true := by
  dsimp only [t177313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197208_ok]
  decide +kernel
def t177312 : CertTree := (.conflictDup 2 4 8 11)
theorem t177312_ok : checkTreeNode 12 85 13 [1,7,12,4,9,6,0,10,11,3,2] [] [] t177312 = true := by
  decide +kernel
def t177311 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177311_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,0,10,11,3,2] [12] [] t177311 = true := by
  decide +kernel
def t177310 : CertTree := (.conflictDup 5 7 8 11)
theorem t177310_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,11,10,12,3,2] [] [] t177310 = true := by
  decide +kernel
def t177309 : CertTree := (.conflictDup 1 3 3 6)
theorem t177309_ok : checkTreeNode 12 85 13 [1,7,12,4,9,6,11,10,0,3,2] [] [] t177309 = true := by
  decide +kernel
def t177308 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177308_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,11,10,0,3,2] [12] [] t177308 = true := by
  decide +kernel
def t177307 : CertTree := (.conflictDup 4 6 8 10)
theorem t177307_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,10,11,12,3,2] [] [] t177307 = true := by
  decide +kernel
def t177306 : CertTree := (.conflictDup 2 4 5 7)
theorem t177306_ok : checkTreeNode 12 85 13 [1,7,12,4,9,6,10,11,0,3,2] [] [] t177306 = true := by
  decide +kernel
def t177305 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177305_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,10,11,0,3,2] [12] [] t177305 = true := by
  decide +kernel
def t176525 : CertTree := (.conflictDup 5 7 8 11)
theorem t176525_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,7,3,12,4,2] [] [] t176525 = true := by
  decide +kernel
def t176524 : CertTree := (.branch false t196626 [(2,t196627),(8,t196628)])
theorem t176524_ok : checkTreeNode 12 85 13 [1,8,0,12,5,11,7,3,0,4,2] [] [] t176524 = true := by
  dsimp only [t176524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196626_ok,t196627_ok,t196628_ok]
  decide +kernel
def t176523 : CertTree := (.conflictDup 0 3 5 8)
theorem t176523_ok : checkTreeNode 12 85 13 [1,8,12,0,5,11,7,3,0,4,2] [] [] t176523 = true := by
  decide +kernel
def t176522 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176522_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,7,3,0,4,2] [12] [] t176522 = true := by
  decide +kernel
def t176521 : CertTree := (.conflictDup 3 5 8 10)
theorem t176521_ok : checkTreeNode 12 85 13 [1,8,0,11,5,0,7,3,12,4,2] [] [] t176521 = true := by
  decide +kernel
def t176520 : CertTree := (.branch false t196623 [(2,t196624),(8,t196625)])
theorem t176520_ok : checkTreeNode 12 85 13 [1,8,0,11,5,12,7,3,0,4,2] [] [] t176520 = true := by
  dsimp only [t176520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196623_ok,t196624_ok,t196625_ok]
  decide +kernel
def t176519 : CertTree := (.branch false t196620 [(5,t196621),(8,t196622)])
theorem t176519_ok : checkTreeNode 12 85 13 [1,8,12,11,5,0,7,3,0,4,2] [] [] t176519 = true := by
  dsimp only [t176519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196620_ok,t196621_ok,t196622_ok]
  decide +kernel
def t176518 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176518_ok : checkTreeNode 12 85 13 [1,8,0,11,5,0,7,3,0,4,2] [12] [] t176518 = true := by
  decide +kernel
def t176517 : CertTree := (.conflictDup 1 3 7 10)
theorem t176517_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,7,3,12,4,2] [] [] t176517 = true := by
  decide +kernel
def t176516 : CertTree := (.conflictDup 1 3 5 7)
theorem t176516_ok : checkTreeNode 12 85 13 [1,8,11,0,5,12,7,3,0,4,2] [] [] t176516 = true := by
  decide +kernel
def t176515 : CertTree := (.branch false t196617 [(5,t196618),(8,t196619)])
theorem t176515_ok : checkTreeNode 12 85 13 [1,8,11,12,5,0,7,3,0,4,2] [] [] t176515 = true := by
  dsimp only [t176515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196617_ok,t196618_ok,t196619_ok]
  decide +kernel
def t176514 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176514_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,7,3,0,4,2] [12] [] t176514 = true := by
  decide +kernel
def t176513 : CertTree := (.branch false t196614 [(6,t196615),(8,t196616)])
theorem t176513_ok : checkTreeNode 12 85 13 [1,9,8,11,5,7,0,3,0,4,2] [] [] t176513 = true := by
  dsimp only [t176513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196614_ok,t196615_ok,t196616_ok]
  decide +kernel
def t176512 : CertTree := (.advance 6 8 t196613)
theorem t176512_ok : checkTreeNode 12 85 13 [1,8,0,11,5,7,10,3,0,4,2] [] [] t176512 = true := by
  dsimp only [t176512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196613_ok]
  decide +kernel
def t176511 : CertTree := (.branch false t196610 [(2,t196611),(8,t196612)])
theorem t176511_ok : checkTreeNode 12 85 13 [1,8,0,10,5,7,11,3,0,4,2] [] [] t176511 = true := by
  dsimp only [t176511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196610_ok,t196611_ok,t196612_ok]
  decide +kernel
def t176510 : CertTree := (.branch false t196607 [(6,t196608),(8,t196609)])
theorem t176510_ok : checkTreeNode 12 85 13 [1,8,11,10,5,7,0,3,0,4,2] [] [] t176510 = true := by
  dsimp only [t176510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196607_ok,t196608_ok,t196609_ok]
  decide +kernel
def t176509 : CertTree := (.branch false t196604 [(6,t196605),(8,t196606)])
theorem t176509_ok : checkTreeNode 12 85 13 [1,8,10,11,5,7,0,3,0,4,2] [] [] t176509 = true := by
  dsimp only [t176509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196604_ok,t196605_ok,t196606_ok]
  decide +kernel
def t176508 : CertTree := (.advance 6 8 t196603)
theorem t176508_ok : checkTreeNode 12 85 13 [1,8,0,7,5,11,10,3,0,4,2] [] [] t176508 = true := by
  dsimp only [t176508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196603_ok]
  decide +kernel
def t176507 : CertTree := (.advance 6 8 t196602)
theorem t176507_ok : checkTreeNode 12 85 13 [1,8,11,7,5,0,10,3,0,4,2] [] [] t176507 = true := by
  dsimp only [t176507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196602_ok]
  decide +kernel
def t176506 : CertTree := (.branch false t196599 [(2,t196600),(8,t196601)])
theorem t176506_ok : checkTreeNode 12 85 13 [1,8,0,7,5,10,11,3,0,4,2] [] [] t176506 = true := by
  dsimp only [t176506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196599_ok,t196600_ok,t196601_ok]
  decide +kernel
def t176505 : CertTree := (.branch false t196596 [(6,t196597),(8,t196598)])
theorem t176505_ok : checkTreeNode 12 85 13 [1,8,11,7,5,10,0,3,0,4,2] [] [] t176505 = true := by
  dsimp only [t176505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196596_ok,t196597_ok,t196598_ok]
  decide +kernel
def t176504 : CertTree := (.branch false t196593 [(5,t196594),(8,t196595)])
theorem t176504_ok : checkTreeNode 12 85 13 [1,8,10,7,5,0,11,3,0,4,2] [] [] t176504 = true := by
  dsimp only [t176504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196593_ok,t196594_ok,t196595_ok]
  decide +kernel
def t144329 : CertTree := (.advance 8 10 t177330)
theorem t144329_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,11,10,9,3,2] [] [] t144329 = true := by
  dsimp only [t144329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177330_ok]
  decide +kernel
def t144328 : CertTree := (.advance 8 10 t177329)
theorem t144328_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,0,10,9,3,2] [] [] t144328 = true := by
  dsimp only [t144328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177329_ok]
  decide +kernel
def t144327 : CertTree := (.conflictDup 1 4 7 10)
theorem t144327_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,0,10,9,3,2] [] [] t144327 = true := by
  decide +kernel
def t144326 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144326_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,0,10,9,3,2] [11] [] t144326 = true := by
  decide +kernel
def t144325 : CertTree := (.advance 8 10 t177328)
theorem t144325_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,10,11,9,3,2] [] [] t144325 = true := by
  dsimp only [t144325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177328_ok]
  decide +kernel
def t144324 : CertTree := (.advance 8 10 t177327)
theorem t144324_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,10,0,9,3,2] [] [] t144324 = true := by
  dsimp only [t144324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177327_ok]
  decide +kernel
def t144323 : CertTree := (.advance 8 10 t177326)
theorem t144323_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,10,0,9,3,2] [] [] t144323 = true := by
  dsimp only [t144323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177326_ok]
  decide +kernel
def t144322 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t144322_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,10,0,9,3,2] [11] [] t144322 = true := by
  decide +kernel
def t144321 : CertTree := (.branch false t177323 [(2,t177324),(4,t177325)])
theorem t144321_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,11,9,10,3,2] [] [] t144321 = true := by
  dsimp only [t144321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177323_ok,t177324_ok,t177325_ok]
  decide +kernel
def t144320 : CertTree := (.conflictDup 3 5 8 11)
theorem t144320_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,0,9,10,3,2] [] [] t144320 = true := by
  decide +kernel
def t144319 : CertTree := (.conflictDup 2 4 8 11)
theorem t144319_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,0,9,10,3,2] [] [] t144319 = true := by
  decide +kernel
def t144318 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144318_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,0,9,10,3,2] [11] [] t144318 = true := by
  decide +kernel
def t144317 : CertTree := (.conflictDup 5 7 8 11)
theorem t144317_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,10,9,11,3,2] [] [] t144317 = true := by
  decide +kernel
def t144316 : CertTree := (.branch false t177320 [(2,t177321),(8,t177322)])
theorem t144316_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,10,9,0,3,2] [] [] t144316 = true := by
  dsimp only [t144316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177320_ok,t177321_ok,t177322_ok]
  decide +kernel
def t144315 : CertTree := (.conflictDup 0 3 6 8)
theorem t144315_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,10,9,0,3,2] [] [] t144315 = true := by
  decide +kernel
def t144314 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144314_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,10,9,0,3,2] [11] [] t144314 = true := by
  decide +kernel
def t144313 : CertTree := (.conflictDup 4 6 8 11)
theorem t144313_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,0,9,11,3,2] [] [] t144313 = true := by
  decide +kernel
def t144312 : CertTree := (.conflictDup 3 6 6 8)
theorem t144312_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,11,9,0,3,2] [] [] t144312 = true := by
  decide +kernel
def t144311 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t144311_ok : checkTreeNode 12 85 12 [1,7,11,4,10,6,0,9,0,3,2] [] [] t144311 = true := by
  decide +kernel
def t144310 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144310_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,0,9,0,3,2] [11] [] t144310 = true := by
  decide +kernel
def t144309 : CertTree := (.conflictDup 2 4 8 10)
theorem t144309_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,0,9,11,3,2] [] [] t144309 = true := by
  decide +kernel
def t144308 : CertTree := (.conflictDup 1 3 5 7)
theorem t144308_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,11,9,0,3,2] [] [] t144308 = true := by
  decide +kernel
def t144307 : CertTree := (.conflictDup 1 3 4 6)
theorem t144307_ok : checkTreeNode 12 85 12 [1,7,10,4,11,6,0,9,0,3,2] [] [] t144307 = true := by
  decide +kernel
def t144306 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144306_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,0,9,0,3,2] [11] [] t144306 = true := by
  decide +kernel
def t144305 : CertTree := (.branch false t177317 [(2,t177318),(4,t177319)])
theorem t144305_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,9,10,11,3,2] [] [] t144305 = true := by
  dsimp only [t144305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177317_ok,t177318_ok,t177319_ok]
  decide +kernel
def t144304 : CertTree := (.conflictDup 3 5 5 7)
theorem t144304_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,9,10,0,3,2] [] [] t144304 = true := by
  decide +kernel
def t144303 : CertTree := (.conflictDup 0 3 6 8)
theorem t144303_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,9,10,0,3,2] [] [] t144303 = true := by
  decide +kernel
def t144302 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144302_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,9,10,0,3,2] [11] [] t144302 = true := by
  decide +kernel
def t144301 : CertTree := (.conflictDup 4 6 8 11)
theorem t144301_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,9,0,11,3,2] [] [] t144301 = true := by
  decide +kernel
def t144300 : CertTree := (.conflictDup 3 6 6 8)
theorem t144300_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,9,11,0,3,2] [] [] t144300 = true := by
  decide +kernel
def t144299 : CertTree := (.conflictDup 2 4 5 7)
theorem t144299_ok : checkTreeNode 12 85 12 [1,7,11,4,10,6,9,0,0,3,2] [] [] t144299 = true := by
  decide +kernel
def t144298 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144298_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,9,0,0,3,2] [11] [] t144298 = true := by
  decide +kernel
def t144297 : CertTree := (.conflictDup 2 4 8 10)
theorem t144297_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,9,0,11,3,2] [] [] t144297 = true := by
  decide +kernel
def t144296 : CertTree := (.branch false t177314 [(4,t177315),(8,t177316)])
theorem t144296_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,9,11,0,3,2] [] [] t144296 = true := by
  dsimp only [t144296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177314_ok,t177315_ok,t177316_ok]
  decide +kernel
def t144295 : CertTree := (.conflictDup 3 5 5 7)
theorem t144295_ok : checkTreeNode 12 85 12 [1,7,10,4,11,6,9,0,0,3,2] [] [] t144295 = true := by
  decide +kernel
def t144294 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t144294_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,9,0,0,3,2] [11] [] t144294 = true := by
  decide +kernel
def t144293 : CertTree := (.branch false t177311 [(2,t177312),(6,t177313)])
theorem t144293_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,0,10,11,3,2] [] [] t144293 = true := by
  dsimp only [t144293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177311_ok,t177312_ok,t177313_ok]
  decide +kernel
def t144292 : CertTree := (.branch false t177308 [(2,t177309),(8,t177310)])
theorem t144292_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,11,10,0,3,2] [] [] t144292 = true := by
  dsimp only [t144292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177308_ok,t177309_ok,t177310_ok]
  decide +kernel
def t144291 : CertTree := (.conflictDup 2 4 4 6)
theorem t144291_ok : checkTreeNode 12 85 12 [1,7,11,4,9,6,0,10,0,3,2] [] [] t144291 = true := by
  decide +kernel
def t144290 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144290_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,0,10,0,3,2] [11] [] t144290 = true := by
  decide +kernel
def t144289 : CertTree := (.conflictDup 5 7 8 11)
theorem t144289_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,10,0,11,3,2] [] [] t144289 = true := by
  decide +kernel
def t144288 : CertTree := (.branch false t177305 [(2,t177306),(8,t177307)])
theorem t144288_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,10,11,0,3,2] [] [] t144288 = true := by
  dsimp only [t144288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177305_ok,t177306_ok,t177307_ok]
  decide +kernel
def t144287 : CertTree := (.conflictDup 2 4 4 6)
theorem t144287_ok : checkTreeNode 12 85 12 [1,7,11,4,9,6,10,0,0,3,2] [] [] t144287 = true := by
  decide +kernel
def t144286 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144286_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,10,0,0,3,2] [11] [] t144286 = true := by
  decide +kernel
def t144285 : CertTree := (.conflictDup 1 3 8 11)
theorem t144285_ok : checkTreeNode 12 85 12 [1,7,9,4,0,6,0,10,11,3,2] [] [] t144285 = true := by
  decide +kernel
def t144284 : CertTree := (.conflictDup 0 4 6 8)
theorem t144284_ok : checkTreeNode 12 85 12 [1,7,9,4,0,6,11,10,0,3,2] [] [] t144284 = true := by
  decide +kernel
def t144283 : CertTree := (.conflictDup 0 3 4 6)
theorem t144283_ok : checkTreeNode 12 85 12 [1,7,9,4,11,6,0,10,0,3,2] [] [] t144283 = true := by
  decide +kernel
def t144282 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144282_ok : checkTreeNode 12 85 12 [1,7,9,4,0,6,0,10,0,3,2] [11] [] t144282 = true := by
  decide +kernel
def t143241 : CertTree := (.conflictDup 4 6 7 9)
theorem t143241_ok : checkTreeNode 12 85 12 [1,0,8,0,5,9,7,3,11,4,2] [] [] t143241 = true := by
  decide +kernel
def t143240 : CertTree := (.conflictDup 2 4 5 8)
theorem t143240_ok : checkTreeNode 12 85 12 [1,0,8,11,5,9,7,3,0,4,2] [] [] t143240 = true := by
  decide +kernel
def t143239 : CertTree := (.conflictDup 1 3 5 8)
theorem t143239_ok : checkTreeNode 12 85 12 [1,11,8,0,5,9,7,3,0,4,2] [] [] t143239 = true := by
  decide +kernel
def t143238 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t143238_ok : checkTreeNode 12 85 12 [1,0,8,0,5,9,7,3,0,4,2] [11] [] t143238 = true := by
  decide +kernel
def t143237 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t143237_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,7,3,11,4,2] [] [] t143237 = true := by
  decide +kernel
def t143236 : CertTree := (.branch false t176522 [(2,t176523),(3,t176524),(8,t176525)])
theorem t143236_ok : checkTreeNode 12 85 12 [1,8,0,0,5,11,7,3,0,4,2] [] [] t143236 = true := by
  dsimp only [t143236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176522_ok,t176523_ok,t176524_ok,t176525_ok]
  decide +kernel
def t143235 : CertTree := (.branch false t176518 [(2,t176519),(5,t176520),(8,t176521)])
theorem t143235_ok : checkTreeNode 12 85 12 [1,8,0,11,5,0,7,3,0,4,2] [] [] t143235 = true := by
  dsimp only [t143235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176518_ok,t176519_ok,t176520_ok,t176521_ok]
  decide +kernel
def t143234 : CertTree := (.branch false t176514 [(3,t176515),(5,t176516),(8,t176517)])
theorem t143234_ok : checkTreeNode 12 85 12 [1,8,11,0,5,0,7,3,0,4,2] [] [] t143234 = true := by
  dsimp only [t143234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176514_ok,t176515_ok,t176516_ok,t176517_ok]
  decide +kernel
def t143233 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t143233_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,7,3,0,4,2] [11] [] t143233 = true := by
  decide +kernel
def t143232 : CertTree := (.conflictDup 3 6 7 11)
theorem t143232_ok : checkTreeNode 12 85 12 [1,9,0,8,5,7,0,3,11,4,2] [] [] t143232 = true := by
  decide +kernel
def t143231 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t143231_ok : checkTreeNode 12 85 12 [1,9,0,8,5,7,11,3,0,4,2] [] [] t143231 = true := by
  decide +kernel
def t143230 : CertTree := (.conflictDup 1 3 3 6)
theorem t143230_ok : checkTreeNode 12 85 12 [1,9,11,8,5,7,0,3,0,4,2] [] [] t143230 = true := by
  decide +kernel
def t143229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143229_ok : checkTreeNode 12 85 12 [1,9,0,8,5,7,0,3,0,4,2] [11] [] t143229 = true := by
  decide +kernel
def t143228 : CertTree := (.conflictDup 1 3 8 11)
theorem t143228_ok : checkTreeNode 12 85 12 [1,9,8,0,5,7,0,3,11,4,2] [] [] t143228 = true := by
  decide +kernel
def t143227 : CertTree := (.conflictDup 0 3 5 7)
theorem t143227_ok : checkTreeNode 12 85 12 [1,9,8,0,5,7,11,3,0,4,2] [] [] t143227 = true := by
  decide +kernel
def t143226 : CertTree := (.advance 4 6 t176513)
theorem t143226_ok : checkTreeNode 12 85 12 [1,9,8,11,5,7,0,3,0,4,2] [] [] t143226 = true := by
  dsimp only [t143226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176513_ok]
  decide +kernel
def t143225 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143225_ok : checkTreeNode 12 85 12 [1,9,8,0,5,7,0,3,0,4,2] [11] [] t143225 = true := by
  decide +kernel
def t143224 : CertTree := (.conflictDup 5 7 8 11)
theorem t143224_ok : checkTreeNode 12 85 12 [1,8,0,0,5,7,10,3,11,4,2] [] [] t143224 = true := by
  decide +kernel
def t143223 : CertTree := (.advance 4 6 t176512)
theorem t143223_ok : checkTreeNode 12 85 12 [1,8,0,11,5,7,10,3,0,4,2] [] [] t143223 = true := by
  dsimp only [t143223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176512_ok]
  decide +kernel
def t143222 : CertTree := (.conflictDup 0 3 5 8)
theorem t143222_ok : checkTreeNode 12 85 12 [1,8,11,0,5,7,10,3,0,4,2] [] [] t143222 = true := by
  decide +kernel
def t143221 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t143221_ok : checkTreeNode 12 85 12 [1,8,0,0,5,7,10,3,0,4,2] [11] [] t143221 = true := by
  decide +kernel
def t143220 : CertTree := (.conflictDup 3 5 8 10)
theorem t143220_ok : checkTreeNode 12 85 12 [1,8,0,10,5,7,0,3,11,4,2] [] [] t143220 = true := by
  decide +kernel
def t143219 : CertTree := (.advance 4 6 t176511)
theorem t143219_ok : checkTreeNode 12 85 12 [1,8,0,10,5,7,11,3,0,4,2] [] [] t143219 = true := by
  dsimp only [t143219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176511_ok]
  decide +kernel
def t143218 : CertTree := (.advance 4 6 t176510)
theorem t143218_ok : checkTreeNode 12 85 12 [1,8,11,10,5,7,0,3,0,4,2] [] [] t143218 = true := by
  dsimp only [t143218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176510_ok]
  decide +kernel
def t143217 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143217_ok : checkTreeNode 12 85 12 [1,8,0,10,5,7,0,3,0,4,2] [11] [] t143217 = true := by
  decide +kernel
def t143216 : CertTree := (.conflictDup 1 3 7 10)
theorem t143216_ok : checkTreeNode 12 85 12 [1,8,10,0,5,7,0,3,11,4,2] [] [] t143216 = true := by
  decide +kernel
def t143215 : CertTree := (.conflictDup 1 3 5 7)
theorem t143215_ok : checkTreeNode 12 85 12 [1,8,10,0,5,7,11,3,0,4,2] [] [] t143215 = true := by
  decide +kernel
def t143214 : CertTree := (.advance 4 6 t176509)
theorem t143214_ok : checkTreeNode 12 85 12 [1,8,10,11,5,7,0,3,0,4,2] [] [] t143214 = true := by
  dsimp only [t143214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176509_ok]
  decide +kernel
def t143213 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143213_ok : checkTreeNode 12 85 12 [1,8,10,0,5,7,0,3,0,4,2] [11] [] t143213 = true := by
  decide +kernel
def t143212 : CertTree := (.conflictDup 3 6 7 11)
theorem t143212_ok : checkTreeNode 12 85 12 [1,9,0,7,5,8,0,3,11,4,2] [] [] t143212 = true := by
  decide +kernel
def t143211 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t143211_ok : checkTreeNode 12 85 12 [1,9,0,7,5,8,11,3,0,4,2] [] [] t143211 = true := by
  decide +kernel
def t143210 : CertTree := (.conflictDup 1 3 3 6)
theorem t143210_ok : checkTreeNode 12 85 12 [1,9,11,7,5,8,0,3,0,4,2] [] [] t143210 = true := by
  decide +kernel
def t143209 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143209_ok : checkTreeNode 12 85 12 [1,9,0,7,5,8,0,3,0,4,2] [11] [] t143209 = true := by
  decide +kernel
def t143208 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t143208_ok : checkTreeNode 12 85 12 [1,8,0,7,5,0,10,3,11,4,2] [] [] t143208 = true := by
  decide +kernel
def t143207 : CertTree := (.advance 3 5 t176508)
theorem t143207_ok : checkTreeNode 12 85 12 [1,8,0,7,5,11,10,3,0,4,2] [] [] t143207 = true := by
  dsimp only [t143207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176508_ok]
  decide +kernel
def t143206 : CertTree := (.advance 3 5 t176507)
theorem t143206_ok : checkTreeNode 12 85 12 [1,8,11,7,5,0,10,3,0,4,2] [] [] t143206 = true := by
  dsimp only [t143206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176507_ok]
  decide +kernel
def t143205 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t143205_ok : checkTreeNode 12 85 12 [1,8,0,7,5,0,10,3,0,4,2] [11] [] t143205 = true := by
  decide +kernel
def t143204 : CertTree := (.conflictDup 4 6 8 10)
theorem t143204_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,0,3,11,4,2] [] [] t143204 = true := by
  decide +kernel
def t143203 : CertTree := (.advance 3 5 t176506)
theorem t143203_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,11,3,0,4,2] [] [] t143203 = true := by
  dsimp only [t143203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176506_ok]
  decide +kernel
def t143202 : CertTree := (.advance 3 5 t176505)
theorem t143202_ok : checkTreeNode 12 85 12 [1,8,11,7,5,10,0,3,0,4,2] [] [] t143202 = true := by
  dsimp only [t143202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176505_ok]
  decide +kernel
def t143201 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143201_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,0,3,0,4,2] [11] [] t143201 = true := by
  decide +kernel
def t143200 : CertTree := (.conflictDup 2 4 8 11)
theorem t143200_ok : checkTreeNode 12 85 12 [1,8,10,7,5,0,0,3,11,4,2] [] [] t143200 = true := by
  decide +kernel
def t143199 : CertTree := (.advance 3 5 t176504)
theorem t143199_ok : checkTreeNode 12 85 12 [1,8,10,7,5,0,11,3,0,4,2] [] [] t143199 = true := by
  dsimp only [t143199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176504_ok]
  decide +kernel
def t143198 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t143198_ok : checkTreeNode 12 85 12 [1,8,10,7,5,11,0,3,0,4,2] [] [] t143198 = true := by
  decide +kernel
def t143197 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t143197_ok : checkTreeNode 12 85 12 [1,8,10,7,5,0,0,3,0,4,2] [11] [] t143197 = true := by
  decide +kernel
def t105274 : CertTree := (.branch false t144326 [(2,t144327),(4,t144328),(6,t144329)])
theorem t105274_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,10,9,3,2] [] [] t105274 = true := by
  dsimp only [t105274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144326_ok,t144327_ok,t144328_ok,t144329_ok]
  decide +kernel
def t105273 : CertTree := (.branch false t144322 [(2,t144323),(4,t144324),(7,t144325)])
theorem t105273_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,10,0,9,3,2] [] [] t105273 = true := by
  dsimp only [t105273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144322_ok,t144323_ok,t144324_ok,t144325_ok]
  decide +kernel
def t105272 : CertTree := (.conflictDup 3 5 8 11)
theorem t105272_ok : checkTreeNode 12 85 11 [1,7,0,4,10,6,0,0,9,3,2] [] [] t105272 = true := by
  decide +kernel
def t105271 : CertTree := (.conflictDup 2 4 8 11)
theorem t105271_ok : checkTreeNode 12 85 11 [1,7,10,4,0,6,0,0,9,3,2] [] [] t105271 = true := by
  decide +kernel
def t105270 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t105270_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,0,9,3,2] [10] [] t105270 = true := by
  decide +kernel
def t105269 : CertTree := (.branch false t144318 [(2,t144319),(4,t144320),(6,t144321)])
theorem t105269_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,9,10,3,2] [] [] t105269 = true := by
  dsimp only [t105269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144318_ok,t144319_ok,t144320_ok,t144321_ok]
  decide +kernel
def t105268 : CertTree := (.branch false t144314 [(2,t144315),(4,t144316),(8,t144317)])
theorem t105268_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,10,9,0,3,2] [] [] t105268 = true := by
  dsimp only [t105268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144314_ok,t144315_ok,t144316_ok,t144317_ok]
  decide +kernel
def t105267 : CertTree := (.branch false t144310 [(2,t144311),(6,t144312),(8,t144313)])
theorem t105267_ok : checkTreeNode 12 85 11 [1,7,0,4,10,6,0,9,0,3,2] [] [] t105267 = true := by
  dsimp only [t105267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144310_ok,t144311_ok,t144312_ok,t144313_ok]
  decide +kernel
def t105266 : CertTree := (.branch false t144306 [(4,t144307),(6,t144308),(8,t144309)])
theorem t105266_ok : checkTreeNode 12 85 11 [1,7,10,4,0,6,0,9,0,3,2] [] [] t105266 = true := by
  dsimp only [t105266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144306_ok,t144307_ok,t144308_ok,t144309_ok]
  decide +kernel
def t105265 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105265_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,9,0,3,2] [10] [] t105265 = true := by
  decide +kernel
def t105264 : CertTree := (.conflictDup 5 7 8 11)
theorem t105264_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,9,0,10,3,2] [] [] t105264 = true := by
  decide +kernel
def t105263 : CertTree := (.branch false t144302 [(2,t144303),(4,t144304),(8,t144305)])
theorem t105263_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,9,10,0,3,2] [] [] t105263 = true := by
  dsimp only [t105263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144302_ok,t144303_ok,t144304_ok,t144305_ok]
  decide +kernel
def t105262 : CertTree := (.branch false t144298 [(2,t144299),(7,t144300),(8,t144301)])
theorem t105262_ok : checkTreeNode 12 85 11 [1,7,0,4,10,6,9,0,0,3,2] [] [] t105262 = true := by
  dsimp only [t105262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144298_ok,t144299_ok,t144300_ok,t144301_ok]
  decide +kernel
def t105261 : CertTree := (.branch false t144294 [(4,t144295),(7,t144296),(8,t144297)])
theorem t105261_ok : checkTreeNode 12 85 11 [1,7,10,4,0,6,9,0,0,3,2] [] [] t105261 = true := by
  dsimp only [t105261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144294_ok,t144295_ok,t144296_ok,t144297_ok]
  decide +kernel
def t105260 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105260_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,9,0,0,3,2] [10] [] t105260 = true := by
  decide +kernel
def t105259 : CertTree := (.conflictDup 4 6 8 11)
theorem t105259_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,0,0,10,3,2] [] [] t105259 = true := by
  decide +kernel
def t105258 : CertTree := (.branch false t144290 [(2,t144291),(6,t144292),(8,t144293)])
theorem t105258_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,0,10,0,3,2] [] [] t105258 = true := by
  dsimp only [t105258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144290_ok,t144291_ok,t144292_ok,t144293_ok]
  decide +kernel
def t105257 : CertTree := (.branch false t144286 [(2,t144287),(7,t144288),(8,t144289)])
theorem t105257_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,10,0,0,3,2] [] [] t105257 = true := by
  dsimp only [t105257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144286_ok,t144287_ok,t144288_ok,t144289_ok]
  decide +kernel
def t105256 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t105256_ok : checkTreeNode 12 85 11 [1,7,10,4,9,6,0,0,0,3,2] [] [] t105256 = true := by
  decide +kernel
def t105255 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105255_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,0,0,0,3,2] [10] [] t105255 = true := by
  decide +kernel
def t105254 : CertTree := (.conflictDup 2 4 8 10)
theorem t105254_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,0,0,10,3,2] [] [] t105254 = true := by
  decide +kernel
def t105253 : CertTree := (.branch false t144282 [(4,t144283),(6,t144284),(8,t144285)])
theorem t105253_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,0,10,0,3,2] [] [] t105253 = true := by
  dsimp only [t105253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144282_ok,t144283_ok,t144284_ok,t144285_ok]
  decide +kernel
def t105252 : CertTree := (.conflictDup 1 3 5 7)
theorem t105252_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,10,0,0,3,2] [] [] t105252 = true := by
  decide +kernel
def t105251 : CertTree := (.conflictDup 1 3 4 6)
theorem t105251_ok : checkTreeNode 12 85 11 [1,7,9,4,10,6,0,0,0,3,2] [] [] t105251 = true := by
  decide +kernel
def t105250 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t105250_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,0,0,0,3,2] [10] [] t105250 = true := by
  decide +kernel
def t103978 : CertTree := (.branch false t143238 [(1,t143239),(3,t143240),(8,t143241)])
theorem t103978_ok : checkTreeNode 12 85 11 [1,0,8,0,5,9,7,3,0,4,2] [] [] t103978 = true := by
  dsimp only [t103978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143238_ok,t143239_ok,t143240_ok,t143241_ok]
  decide +kernel
def t103977 : CertTree := (.branch false t143233 [(2,t143234),(3,t143235),(5,t143236),(8,t143237)])
theorem t103977_ok : checkTreeNode 12 85 11 [1,8,0,0,5,0,7,3,0,4,2] [] [] t103977 = true := by
  dsimp only [t103977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143233_ok,t143234_ok,t143235_ok,t143236_ok,t143237_ok]
  decide +kernel
def t103976 : CertTree := (.branch false t143229 [(2,t143230),(6,t143231),(8,t143232)])
theorem t103976_ok : checkTreeNode 12 85 11 [1,9,0,8,5,7,0,3,0,4,2] [] [] t103976 = true := by
  dsimp only [t103976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143229_ok,t143230_ok,t143231_ok,t143232_ok]
  decide +kernel
def t103975 : CertTree := (.branch false t143225 [(3,t143226),(6,t143227),(8,t143228)])
theorem t103975_ok : checkTreeNode 12 85 11 [1,9,8,0,5,7,0,3,0,4,2] [] [] t103975 = true := by
  dsimp only [t103975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143225_ok,t143226_ok,t143227_ok,t143228_ok]
  decide +kernel
def t103974 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t103974_ok : checkTreeNode 12 85 11 [1,8,0,0,5,7,0,3,10,4,2] [] [] t103974 = true := by
  decide +kernel
def t103973 : CertTree := (.branch false t143221 [(2,t143222),(3,t143223),(8,t143224)])
theorem t103973_ok : checkTreeNode 12 85 11 [1,8,0,0,5,7,10,3,0,4,2] [] [] t103973 = true := by
  dsimp only [t103973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143221_ok,t143222_ok,t143223_ok,t143224_ok]
  decide +kernel
def t103972 : CertTree := (.branch false t143217 [(2,t143218),(6,t143219),(8,t143220)])
theorem t103972_ok : checkTreeNode 12 85 11 [1,8,0,10,5,7,0,3,0,4,2] [] [] t103972 = true := by
  dsimp only [t103972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143217_ok,t143218_ok,t143219_ok,t143220_ok]
  decide +kernel
def t103971 : CertTree := (.branch false t143213 [(3,t143214),(6,t143215),(8,t143216)])
theorem t103971_ok : checkTreeNode 12 85 11 [1,8,10,0,5,7,0,3,0,4,2] [] [] t103971 = true := by
  dsimp only [t103971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143213_ok,t143214_ok,t143215_ok,t143216_ok]
  decide +kernel
def t103970 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103970_ok : checkTreeNode 12 85 11 [1,8,0,0,5,7,0,3,0,4,2] [10] [] t103970 = true := by
  decide +kernel
def t103969 : CertTree := (.branch false t143209 [(2,t143210),(6,t143211),(8,t143212)])
theorem t103969_ok : checkTreeNode 12 85 11 [1,9,0,7,5,8,0,3,0,4,2] [] [] t103969 = true := by
  dsimp only [t103969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143209_ok,t143210_ok,t143211_ok,t143212_ok]
  decide +kernel
def t103968 : CertTree := (.dual 5 [(1,p 0x13346314318824318818c2),(1,p 0x1134631418c6)] [])
theorem t103968_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,0,3,10,4,2] [] [] t103968 = true := by
  decide +kernel
def t103967 : CertTree := (.branch false t143205 [(2,t143206),(5,t143207),(8,t143208)])
theorem t103967_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,10,3,0,4,2] [] [] t103967 = true := by
  dsimp only [t103967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143205_ok,t143206_ok,t143207_ok,t143208_ok]
  decide +kernel
def t103966 : CertTree := (.branch false t143201 [(2,t143202),(6,t143203),(8,t143204)])
theorem t103966_ok : checkTreeNode 12 85 11 [1,8,0,7,5,10,0,3,0,4,2] [] [] t103966 = true := by
  dsimp only [t103966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143201_ok,t143202_ok,t143203_ok,t143204_ok]
  decide +kernel
def t103965 : CertTree := (.branch false t143197 [(5,t143198),(6,t143199),(8,t143200)])
theorem t103965_ok : checkTreeNode 12 85 11 [1,8,10,7,5,0,0,3,0,4,2] [] [] t103965 = true := by
  dsimp only [t103965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143197_ok,t143198_ok,t143199_ok,t143200_ok]
  decide +kernel
def t103964 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103964_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,0,3,0,4,2] [10] [] t103964 = true := by
  decide +kernel
def t67465 : CertTree := (.branch false t105270 [(2,t105271),(4,t105272),(6,t105273),(7,t105274)])
theorem t67465_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,0,0,9,3,2] [] [] t67465 = true := by
  dsimp only [t67465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105270_ok,t105271_ok,t105272_ok,t105273_ok,t105274_ok]
  decide +kernel
def t67464 : CertTree := (.branch false t105265 [(2,t105266),(4,t105267),(6,t105268),(8,t105269)])
theorem t67464_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,0,9,0,3,2] [] [] t67464 = true := by
  dsimp only [t67464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105265_ok,t105266_ok,t105267_ok,t105268_ok,t105269_ok]
  decide +kernel
def t67463 : CertTree := (.branch false t105260 [(2,t105261),(4,t105262),(7,t105263),(8,t105264)])
theorem t67463_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,9,0,0,3,2] [] [] t67463 = true := by
  dsimp only [t67463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105260_ok,t105261_ok,t105262_ok,t105263_ok,t105264_ok]
  decide +kernel
def t67462 : CertTree := (.branch false t105255 [(2,t105256),(6,t105257),(7,t105258),(8,t105259)])
theorem t67462_ok : checkTreeNode 12 85 10 [1,7,0,4,9,6,0,0,0,3,2] [] [] t67462 = true := by
  dsimp only [t67462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105255_ok,t105256_ok,t105257_ok,t105258_ok,t105259_ok]
  decide +kernel
def t67461 : CertTree := (.branch false t105250 [(4,t105251),(6,t105252),(7,t105253),(8,t105254)])
theorem t67461_ok : checkTreeNode 12 85 10 [1,7,9,4,0,6,0,0,0,3,2] [] [] t67461 = true := by
  dsimp only [t67461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105250_ok,t105251_ok,t105252_ok,t105253_ok,t105254_ok]
  decide +kernel
def t67460 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t67460_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,0,0,0,3,2] [9] [] t67460 = true := by
  decide +kernel
def t66060 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t66060_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,7,3,9,4,2] [] [] t66060 = true := by
  decide +kernel
def t66059 : CertTree := (.advance 6 8 t103978)
theorem t66059_ok : checkTreeNode 12 85 10 [1,0,8,0,5,9,7,3,0,4,2] [] [] t66059 = true := by
  dsimp only [t66059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103978_ok]
  decide +kernel
def t66058 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x5cb4a05a4e448314318818c3162882),(556,p 0xa1082)] [])
theorem t66058_ok : checkTreeNode 12 85 10 [1,0,8,9,5,0,7,3,0,4,2] [] [] t66058 = true := by
  decide +kernel
def t66057 : CertTree := (.conflictDup 0 2 6 8)
theorem t66057_ok : checkTreeNode 12 85 10 [1,9,8,0,5,0,7,3,0,4,2] [] [] t66057 = true := by
  decide +kernel
def t66056 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t66056_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,7,3,0,4,2] [9] [] t66056 = true := by
  decide +kernel
def t66055 : CertTree := (.advance 6 8 t103977)
theorem t66055_ok : checkTreeNode 12 85 10 [1,8,0,0,5,0,7,3,0,4,2] [] [] t66055 = true := by
  dsimp only [t66055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103977_ok]
  decide +kernel
def t66054 : CertTree := (.conflictDup 3 5 8 10)
theorem t66054_ok : checkTreeNode 12 85 10 [1,0,0,8,5,7,0,3,9,4,2] [] [] t66054 = true := by
  decide +kernel
def t66053 : CertTree := (.conflictDup 4 6 6 8)
theorem t66053_ok : checkTreeNode 12 85 10 [1,0,0,8,5,7,9,3,0,4,2] [] [] t66053 = true := by
  decide +kernel
def t66052 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t66052_ok : checkTreeNode 12 85 10 [1,0,9,8,5,7,0,3,0,4,2] [] [] t66052 = true := by
  decide +kernel
def t66051 : CertTree := (.advance 0 2 t103976)
theorem t66051_ok : checkTreeNode 12 85 10 [1,9,0,8,5,7,0,3,0,4,2] [] [] t66051 = true := by
  dsimp only [t66051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103976_ok]
  decide +kernel
def t66050 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t66050_ok : checkTreeNode 12 85 10 [1,0,0,8,5,7,0,3,0,4,2] [9] [] t66050 = true := by
  decide +kernel
def t66049 : CertTree := (.conflictDup 4 6 7 9)
theorem t66049_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,0,3,9,4,2] [] [] t66049 = true := by
  decide +kernel
def t66048 : CertTree := (.conflictDup 4 6 6 8)
theorem t66048_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,9,3,0,4,2] [] [] t66048 = true := by
  decide +kernel
def t66047 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t66047_ok : checkTreeNode 12 85 10 [1,0,8,9,5,7,0,3,0,4,2] [] [] t66047 = true := by
  decide +kernel
def t66046 : CertTree := (.advance 0 2 t103975)
theorem t66046_ok : checkTreeNode 12 85 10 [1,9,8,0,5,7,0,3,0,4,2] [] [] t66046 = true := by
  dsimp only [t66046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103975_ok]
  decide +kernel
def t66045 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t66045_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,0,3,0,4,2] [9] [] t66045 = true := by
  decide +kernel
def t66044 : CertTree := (.branch false t103970 [(2,t103971),(3,t103972),(6,t103973),(8,t103974)])
theorem t66044_ok : checkTreeNode 12 85 10 [1,8,0,0,5,7,0,3,0,4,2] [] [] t66044 = true := by
  dsimp only [t66044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103970_ok,t103971_ok,t103972_ok,t103973_ok,t103974_ok]
  decide +kernel
def t66043 : CertTree := (.conflictDup 4 6 8 10)
theorem t66043_ok : checkTreeNode 12 85 10 [1,0,0,7,5,8,0,3,9,4,2] [] [] t66043 = true := by
  decide +kernel
def t66042 : CertTree := (.conflictDup 3 5 6 8)
theorem t66042_ok : checkTreeNode 12 85 10 [1,0,0,7,5,8,9,3,0,4,2] [] [] t66042 = true := by
  decide +kernel
def t66041 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t66041_ok : checkTreeNode 12 85 10 [1,0,9,7,5,8,0,3,0,4,2] [] [] t66041 = true := by
  decide +kernel
def t66040 : CertTree := (.advance 0 2 t103969)
theorem t66040_ok : checkTreeNode 12 85 10 [1,9,0,7,5,8,0,3,0,4,2] [] [] t66040 = true := by
  dsimp only [t66040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103969_ok]
  decide +kernel
def t66039 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t66039_ok : checkTreeNode 12 85 10 [1,0,0,7,5,8,0,3,0,4,2] [9] [] t66039 = true := by
  decide +kernel
def t66038 : CertTree := (.branch false t103964 [(2,t103965),(5,t103966),(6,t103967),(8,t103968)])
theorem t66038_ok : checkTreeNode 12 85 10 [1,8,0,7,5,0,0,3,0,4,2] [] [] t66038 = true := by
  dsimp only [t66038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103964_ok,t103965_ok,t103966_ok,t103967_ok,t103968_ok]
  decide +kernel
def t36289 : CertTree := (.branch false t67460 [(2,t67461),(4,t67462),(6,t67463),(7,t67464),(8,t67465)])
theorem t36289_ok : checkTreeNode 12 85 9 [1,7,0,4,0,6,0,0,0,3,2] [] [] t36289 = true := by
  dsimp only [t36289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67460_ok,t67461_ok,t67462_ok,t67463_ok,t67464_ok,t67465_ok]
  decide +kernel
def t35467 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t35467_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,7,3,8,4,2] [] [] t35467 = true := by
  decide +kernel
def t35466 : CertTree := (.dual 10003 [(185,p 0xb96940b49c5a4c2d252289a3082),(556,p 0xb96940b49c5a4c2525226962882),(370,p 0x1238a1082),(1482,p 0x38a1082)] [])
theorem t35466_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,7,3,0,4,2] [] [] t35466 = true := by
  decide +kernel
def t35465 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882),(789,p 0xa1082)] [])
theorem t35465_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,7,3,0,4,2] [] [] t35465 = true := by
  decide +kernel
def t35464 : CertTree := (.branch false t66056 [(1,t66057),(3,t66058),(5,t66059),(8,t66060)])
theorem t35464_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,7,3,0,4,2] [] [] t35464 = true := by
  dsimp only [t35464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66056_ok,t66057_ok,t66058_ok,t66059_ok,t66060_ok]
  decide +kernel
def t35463 : CertTree := (.advance 0 2 t66055)
theorem t35463_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,7,3,0,4,2] [] [] t35463 = true := by
  dsimp only [t35463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66055_ok]
  decide +kernel
def t35462 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t35462_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,7,3,0,4,2] [8] [] t35462 = true := by
  decide +kernel
def t35461 : CertTree := (.conflictDup 4 6 8 10)
theorem t35461_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,0,3,8,4,2] [] [] t35461 = true := by
  decide +kernel
def t35460 : CertTree := (.dual 10003 [(185,p 0xb96940b49c5a4c2d252289a3082),(556,p 0xb96940b49c5a4c2525226962882),(370,p 0x1238a1082),(1482,p 0x38a1082)] [])
theorem t35460_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,8,3,0,4,2] [] [] t35460 = true := by
  decide +kernel
def t35459 : CertTree := (.branch false t66050 [(1,t66051),(2,t66052),(6,t66053),(8,t66054)])
theorem t35459_ok : checkTreeNode 12 85 9 [1,0,0,8,5,7,0,3,0,4,2] [] [] t35459 = true := by
  dsimp only [t35459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66050_ok,t66051_ok,t66052_ok,t66053_ok,t66054_ok]
  decide +kernel
def t35458 : CertTree := (.branch false t66045 [(1,t66046),(3,t66047),(6,t66048),(8,t66049)])
theorem t35458_ok : checkTreeNode 12 85 9 [1,0,8,0,5,7,0,3,0,4,2] [] [] t35458 = true := by
  dsimp only [t35458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66045_ok,t66046_ok,t66047_ok,t66048_ok,t66049_ok]
  decide +kernel
def t35457 : CertTree := (.advance 0 2 t66044)
theorem t35457_ok : checkTreeNode 12 85 9 [1,8,0,0,5,7,0,3,0,4,2] [] [] t35457 = true := by
  dsimp only [t35457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66044_ok]
  decide +kernel
def t35456 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t35456_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,0,3,0,4,2] [8] [] t35456 = true := by
  decide +kernel
def t35455 : CertTree := (.conflictDup 3 5 8 10)
theorem t35455_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,0,3,8,4,2] [] [] t35455 = true := by
  decide +kernel
def t35454 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882),(789,p 0xa1082)] [])
theorem t35454_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,8,3,0,4,2] [] [] t35454 = true := by
  decide +kernel
def t35453 : CertTree := (.branch false t66039 [(1,t66040),(2,t66041),(6,t66042),(8,t66043)])
theorem t35453_ok : checkTreeNode 12 85 9 [1,0,0,7,5,8,0,3,0,4,2] [] [] t35453 = true := by
  dsimp only [t35453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66039_ok,t66040_ok,t66041_ok,t66042_ok,t66043_ok]
  decide +kernel
def t35452 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35452_ok : checkTreeNode 12 85 9 [1,0,8,7,5,0,0,3,0,4,2] [] [] t35452 = true := by
  decide +kernel
def t35451 : CertTree := (.advance 0 2 t66038)
theorem t35451_ok : checkTreeNode 12 85 9 [1,8,0,7,5,0,0,3,0,4,2] [] [] t35451 = true := by
  dsimp only [t35451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66038_ok]
  decide +kernel
def t35450 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t35450_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,0,3,0,4,2] [8] [] t35450 = true := by
  decide +kernel
def t18424 : CertTree := (.advance 0 2 t36289)
theorem t18424_ok : checkTreeNode 12 85 8 [1,7,0,4,0,6,0,0,0,3,2] [] [] t18424 = true := by
  dsimp only [t18424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36289_ok]
  decide +kernel
def t18423 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t18423_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,0,0,3,2] [7] [] t18423 = true := by
  decide +kernel
def t17946 : CertTree := (.dual 2 [(1,p 0x44d18c51638a1082)] [])
theorem t17946_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,0,3,7,4,2] [] [] t17946 = true := by
  decide +kernel
def t17945 : CertTree := (.branch false t35462 [(1,t35463),(2,t35464),(3,t35465),(5,t35466),(8,t35467)])
theorem t17945_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,7,3,0,4,2] [] [] t17945 = true := by
  dsimp only [t17945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35462_ok,t35463_ok,t35464_ok,t35465_ok,t35466_ok,t35467_ok]
  decide +kernel
def t17944 : CertTree := (.branch false t35456 [(1,t35457),(2,t35458),(3,t35459),(6,t35460),(8,t35461)])
theorem t17944_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,0,3,0,4,2] [] [] t17944 = true := by
  dsimp only [t17944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35456_ok,t35457_ok,t35458_ok,t35459_ok,t35460_ok,t35461_ok]
  decide +kernel
def t17943 : CertTree := (.branch false t35450 [(1,t35451),(2,t35452),(5,t35453),(6,t35454),(8,t35455)])
theorem t17943_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,0,3,0,4,2] [] [] t17943 = true := by
  dsimp only [t17943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35450_ok,t35451_ok,t35452_ok,t35453_ok,t35454_ok,t35455_ok]
  decide +kernel
end Pure12L85
