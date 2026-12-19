import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230292 : CertTree := (.conflictDup 0 3 6 9)
theorem t230292_ok : checkTreeNode 11 72 18 [4,2,17,13,1,8,11,5,7,3] [] [] t230292 = true := by
  decide +kernel
def t230291 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230291_ok : checkTreeNode 11 72 18 [4,2,0,13,1,8,11,5,7,3] [17] [] t230291 = true := by
  decide +kernel
def t230290 : CertTree := (.conflictDup 2 5 6 10)
theorem t230290_ok : checkTreeNode 11 72 18 [4,2,17,8,1,13,11,5,7,3] [] [] t230290 = true := by
  decide +kernel
def t230289 : CertTree := (.dual 1 [] [])
theorem t230289_ok : checkTreeNode 11 72 18 [4,2,0,8,1,13,11,5,7,3] [17] [] t230289 = true := by
  decide +kernel
def t230288 : CertTree := (.conflictDup 0 3 6 10)
theorem t230288_ok : checkTreeNode 11 72 18 [4,2,17,9,1,14,7,5,8,3] [] [] t230288 = true := by
  decide +kernel
def t230287 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230287_ok : checkTreeNode 11 72 18 [4,2,0,9,1,14,7,5,8,3] [17] [] t230287 = true := by
  decide +kernel
def t229776 : CertTree := (.branch false t230291 [(2,t230292)])
theorem t229776_ok : checkTreeNode 11 72 17 [4,2,0,13,1,8,11,5,7,3] [] [] t229776 = true := by
  dsimp only [t229776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230291_ok,t230292_ok]
  decide +kernel
def t229775 : CertTree := (.branch false t230289 [(2,t230290)])
theorem t229775_ok : checkTreeNode 11 72 17 [4,2,0,8,1,13,11,5,7,3] [] [] t229775 = true := by
  dsimp only [t229775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230289_ok,t230290_ok]
  decide +kernel
def t229774 : CertTree := (.branch false t230287 [(2,t230288)])
theorem t229774_ok : checkTreeNode 11 72 17 [4,2,0,9,1,14,7,5,8,3] [] [] t229774 = true := by
  dsimp only [t229774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230287_ok,t230288_ok]
  decide +kernel
def t229773 : CertTree := (.conflictDup 1 6 6 10)
theorem t229773_ok : checkTreeNode 11 72 17 [4,2,13,10,1,7,16,5,9,3] [] [] t229773 = true := by
  decide +kernel
def t229772 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229772_ok : checkTreeNode 11 72 17 [4,2,13,10,1,7,0,5,9,3] [16] [] t229772 = true := by
  decide +kernel
def t229771 : CertTree := (.conflictDup 1 3 7 10)
theorem t229771_ok : checkTreeNode 11 72 17 [4,2,16,7,1,11,9,5,10,3] [] [] t229771 = true := by
  decide +kernel
def t229770 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229770_ok : checkTreeNode 11 72 17 [4,2,0,7,1,11,9,5,10,3] [16] [] t229770 = true := by
  decide +kernel
def t228365 : CertTree := (.conflictDup 1 3 7 10)
theorem t228365_ok : checkTreeNode 11 72 16 [4,2,15,10,1,12,7,9,5,3] [] [] t228365 = true := by
  decide +kernel
def t228364 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228364_ok : checkTreeNode 11 72 16 [4,2,0,10,1,12,7,9,5,3] [15] [] t228364 = true := by
  decide +kernel
def t228363 : CertTree := (.advance 6 8 t229776)
theorem t228363_ok : checkTreeNode 11 72 16 [4,2,0,13,1,8,11,5,7,3] [] [] t228363 = true := by
  dsimp only [t228363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229776_ok]
  decide +kernel
def t228362 : CertTree := (.advance 6 8 t229775)
theorem t228362_ok : checkTreeNode 11 72 16 [4,2,0,8,1,13,11,5,7,3] [] [] t228362 = true := by
  dsimp only [t228362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229775_ok]
  decide +kernel
def t228361 : CertTree := (.advance 7 10 t229774)
theorem t228361_ok : checkTreeNode 11 72 16 [4,2,0,9,1,14,7,5,8,3] [] [] t228361 = true := by
  dsimp only [t228361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229774_ok]
  decide +kernel
def t228360 : CertTree := (.branch false t229772 [(6,t229773)])
theorem t228360_ok : checkTreeNode 11 72 16 [4,2,13,10,1,7,0,5,9,3] [] [] t228360 = true := by
  dsimp only [t228360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229772_ok,t229773_ok]
  decide +kernel
def t228359 : CertTree := (.branch false t229770 [(2,t229771)])
theorem t228359_ok : checkTreeNode 11 72 16 [4,2,0,7,1,11,9,5,10,3] [] [] t228359 = true := by
  dsimp only [t228359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229770_ok,t229771_ok]
  decide +kernel
def t225532 : CertTree := (.branch false t228364 [(2,t228365)])
theorem t225532_ok : checkTreeNode 11 72 15 [4,2,0,10,1,12,7,9,5,3] [] [] t225532 = true := by
  dsimp only [t225532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228364_ok,t228365_ok]
  decide +kernel
def t225531 : CertTree := (.conflictDup 0 3 7 9)
theorem t225531_ok : checkTreeNode 11 72 15 [4,2,13,11,1,9,7,14,5,3] [] [] t225531 = true := by
  decide +kernel
def t225530 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225530_ok : checkTreeNode 11 72 15 [4,2,13,11,1,9,7,0,5,3] [14] [] t225530 = true := by
  decide +kernel
def t225529 : CertTree := (.advance 7 10 t228363)
theorem t225529_ok : checkTreeNode 11 72 15 [4,2,0,13,1,8,11,5,7,3] [] [] t225529 = true := by
  dsimp only [t225529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228363_ok]
  decide +kernel
def t225528 : CertTree := (.advance 7 10 t228362)
theorem t225528_ok : checkTreeNode 11 72 15 [4,2,0,8,1,13,11,5,7,3] [] [] t225528 = true := by
  dsimp only [t225528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228362_ok]
  decide +kernel
def t225527 : CertTree := (.advance 4 6 t228361)
theorem t225527_ok : checkTreeNode 11 72 15 [4,2,0,9,1,14,7,5,8,3] [] [] t225527 = true := by
  dsimp only [t225527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228361_ok]
  decide +kernel
def t225526 : CertTree := (.conflictDup 1 3 7 10)
theorem t225526_ok : checkTreeNode 11 72 15 [4,2,14,9,1,0,7,5,8,3] [] [] t225526 = true := by
  decide +kernel
def t225525 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225525_ok : checkTreeNode 11 72 15 [4,2,0,9,1,0,7,5,8,3] [14] [] t225525 = true := by
  decide +kernel
def t225524 : CertTree := (.advance 1 3 t228360)
theorem t225524_ok : checkTreeNode 11 72 15 [4,2,13,10,1,7,0,5,9,3] [] [] t225524 = true := by
  dsimp only [t225524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228360_ok]
  decide +kernel
def t225523 : CertTree := (.advance 7 9 t228359)
theorem t225523_ok : checkTreeNode 11 72 15 [4,2,0,7,1,11,9,5,10,3] [] [] t225523 = true := by
  dsimp only [t225523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228359_ok]
  decide +kernel
def t219698 : CertTree := (.conflictDup 3 6 6 10)
theorem t219698_ok : checkTreeNode 11 72 14 [4,2,0,13,1,10,9,7,5,3] [] [] t219698 = true := by
  decide +kernel
def t219697 : CertTree := (.conflictDup 1 3 7 10)
theorem t219697_ok : checkTreeNode 11 72 14 [4,2,13,0,1,10,9,7,5,3] [] [] t219697 = true := by
  decide +kernel
def t219696 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219696_ok : checkTreeNode 11 72 14 [4,2,0,0,1,10,9,7,5,3] [13] [] t219696 = true := by
  decide +kernel
def t219695 : CertTree := (.conflictDup 3 6 6 10)
theorem t219695_ok : checkTreeNode 11 72 14 [4,2,0,10,1,13,9,7,5,3] [] [] t219695 = true := by
  decide +kernel
def t219694 : CertTree := (.conflictDup 1 3 7 10)
theorem t219694_ok : checkTreeNode 11 72 14 [4,2,13,10,1,0,9,7,5,3] [] [] t219694 = true := by
  decide +kernel
def t219693 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219693_ok : checkTreeNode 11 72 14 [4,2,0,10,1,0,9,7,5,3] [13] [] t219693 = true := by
  decide +kernel
def t219692 : CertTree := (.conflictDup 3 6 6 9)
theorem t219692_ok : checkTreeNode 11 72 14 [4,2,0,13,1,9,11,7,5,3] [] [] t219692 = true := by
  decide +kernel
def t219691 : CertTree := (.conflictDup 1 3 7 10)
theorem t219691_ok : checkTreeNode 11 72 14 [4,2,13,0,1,9,11,7,5,3] [] [] t219691 = true := by
  decide +kernel
def t219690 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219690_ok : checkTreeNode 11 72 14 [4,2,0,0,1,9,11,7,5,3] [13] [] t219690 = true := by
  decide +kernel
def t219689 : CertTree := (.conflictDup 3 6 6 9)
theorem t219689_ok : checkTreeNode 11 72 14 [4,2,0,9,1,13,11,7,5,3] [] [] t219689 = true := by
  decide +kernel
def t219688 : CertTree := (.conflictDup 1 3 7 10)
theorem t219688_ok : checkTreeNode 11 72 14 [4,2,13,9,1,0,11,7,5,3] [] [] t219688 = true := by
  decide +kernel
def t219687 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219687_ok : checkTreeNode 11 72 14 [4,2,0,9,1,0,11,7,5,3] [13] [] t219687 = true := by
  decide +kernel
def t219686 : CertTree := (.advance 7 9 t225532)
theorem t219686_ok : checkTreeNode 11 72 14 [4,2,0,10,1,12,7,9,5,3] [] [] t219686 = true := by
  dsimp only [t219686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225532_ok]
  decide +kernel
def t219685 : CertTree := (.conflictDup 3 6 7 10)
theorem t219685_ok : checkTreeNode 11 72 14 [4,2,0,11,1,9,7,13,5,3] [] [] t219685 = true := by
  decide +kernel
def t219684 : CertTree := (.branch false t225530 [(7,t225531)])
theorem t219684_ok : checkTreeNode 11 72 14 [4,2,13,11,1,9,7,0,5,3] [] [] t219684 = true := by
  dsimp only [t219684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225530_ok,t225531_ok]
  decide +kernel
def t219683 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219683_ok : checkTreeNode 11 72 14 [4,2,0,11,1,9,7,0,5,3] [13] [] t219683 = true := by
  decide +kernel
def t219682 : CertTree := (.conflictDup 3 6 7 10)
theorem t219682_ok : checkTreeNode 11 72 14 [4,2,0,9,1,11,7,13,5,3] [] [] t219682 = true := by
  decide +kernel
def t219681 : CertTree := (.conflictDup 0 3 4 7)
theorem t219681_ok : checkTreeNode 11 72 14 [4,2,13,9,1,11,7,0,5,3] [] [] t219681 = true := by
  decide +kernel
def t219680 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219680_ok : checkTreeNode 11 72 14 [4,2,0,9,1,11,7,0,5,3] [13] [] t219680 = true := by
  decide +kernel
def t219679 : CertTree := (.advance 3 5 t225529)
theorem t219679_ok : checkTreeNode 11 72 14 [4,2,0,13,1,8,11,5,7,3] [] [] t219679 = true := by
  dsimp only [t219679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225529_ok]
  decide +kernel
def t219678 : CertTree := (.conflictDup 1 3 7 10)
theorem t219678_ok : checkTreeNode 11 72 14 [4,2,13,0,1,8,11,5,7,3] [] [] t219678 = true := by
  decide +kernel
def t219677 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219677_ok : checkTreeNode 11 72 14 [4,2,0,0,1,8,11,5,7,3] [13] [] t219677 = true := by
  decide +kernel
def t219676 : CertTree := (.advance 4 6 t225528)
theorem t219676_ok : checkTreeNode 11 72 14 [4,2,0,8,1,13,11,5,7,3] [] [] t219676 = true := by
  dsimp only [t219676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225528_ok]
  decide +kernel
def t219675 : CertTree := (.conflictDup 1 3 7 10)
theorem t219675_ok : checkTreeNode 11 72 14 [4,2,13,8,1,0,11,5,7,3] [] [] t219675 = true := by
  decide +kernel
def t219674 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219674_ok : checkTreeNode 11 72 14 [4,2,0,8,1,0,11,5,7,3] [13] [] t219674 = true := by
  decide +kernel
def t219673 : CertTree := (.branch false t225525 [(2,t225526),(5,t225527)])
theorem t219673_ok : checkTreeNode 11 72 14 [4,2,0,9,1,0,7,5,8,3] [] [] t219673 = true := by
  dsimp only [t219673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225525_ok,t225526_ok,t225527_ok]
  decide +kernel
def t219672 : CertTree := (.conflictDup 3 6 6 8)
theorem t219672_ok : checkTreeNode 11 72 14 [4,2,0,10,1,7,13,5,9,3] [] [] t219672 = true := by
  decide +kernel
def t219671 : CertTree := (.advance 7 9 t225524)
theorem t219671_ok : checkTreeNode 11 72 14 [4,2,13,10,1,7,0,5,9,3] [] [] t219671 = true := by
  dsimp only [t219671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225524_ok]
  decide +kernel
def t219670 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t219670_ok : checkTreeNode 11 72 14 [4,2,0,10,1,7,0,5,9,3] [13] [] t219670 = true := by
  decide +kernel
def t219669 : CertTree := (.conflictDup 3 6 6 8)
theorem t219669_ok : checkTreeNode 11 72 14 [4,2,0,7,1,10,13,5,9,3] [] [] t219669 = true := by
  decide +kernel
def t219668 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t219668_ok : checkTreeNode 11 72 14 [4,2,13,7,1,10,0,5,9,3] [] [] t219668 = true := by
  decide +kernel
def t219667 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t219667_ok : checkTreeNode 11 72 14 [4,2,0,7,1,10,0,5,9,3] [13] [] t219667 = true := by
  decide +kernel
def t219666 : CertTree := (.advance 6 8 t225523)
theorem t219666_ok : checkTreeNode 11 72 14 [4,2,0,7,1,11,9,5,10,3] [] [] t219666 = true := by
  dsimp only [t219666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225523_ok]
  decide +kernel
def t206614 : CertTree := (.branch false t219696 [(2,t219697),(3,t219698)])
theorem t206614_ok : checkTreeNode 11 72 13 [4,2,0,0,1,10,9,7,5,3] [] [] t206614 = true := by
  dsimp only [t206614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219696_ok,t219697_ok,t219698_ok]
  decide +kernel
def t206613 : CertTree := (.branch false t219693 [(2,t219694),(5,t219695)])
theorem t206613_ok : checkTreeNode 11 72 13 [4,2,0,10,1,0,9,7,5,3] [] [] t206613 = true := by
  dsimp only [t206613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219693_ok,t219694_ok,t219695_ok]
  decide +kernel
def t206612 : CertTree := (.branch false t219690 [(2,t219691),(3,t219692)])
theorem t206612_ok : checkTreeNode 11 72 13 [4,2,0,0,1,9,11,7,5,3] [] [] t206612 = true := by
  dsimp only [t206612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219690_ok,t219691_ok,t219692_ok]
  decide +kernel
def t206611 : CertTree := (.branch false t219687 [(2,t219688),(5,t219689)])
theorem t206611_ok : checkTreeNode 11 72 13 [4,2,0,9,1,0,11,7,5,3] [] [] t206611 = true := by
  dsimp only [t206611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219687_ok,t219688_ok,t219689_ok]
  decide +kernel
def t206610 : CertTree := (.advance 4 6 t219686)
theorem t206610_ok : checkTreeNode 11 72 13 [4,2,0,10,1,12,7,9,5,3] [] [] t206610 = true := by
  dsimp only [t206610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219686_ok]
  decide +kernel
def t206609 : CertTree := (.conflictDup 1 3 7 9)
theorem t206609_ok : checkTreeNode 11 72 13 [4,2,12,10,1,0,7,9,5,3] [] [] t206609 = true := by
  decide +kernel
def t206608 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t206608_ok : checkTreeNode 11 72 13 [4,2,0,10,1,0,7,9,5,3] [12] [] t206608 = true := by
  decide +kernel
def t206607 : CertTree := (.branch false t219683 [(2,t219684),(7,t219685)])
theorem t206607_ok : checkTreeNode 11 72 13 [4,2,0,11,1,9,7,0,5,3] [] [] t206607 = true := by
  dsimp only [t206607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219683_ok,t219684_ok,t219685_ok]
  decide +kernel
def t206606 : CertTree := (.conflictDup 5 7 7 10)
theorem t206606_ok : checkTreeNode 11 72 13 [4,2,0,9,1,12,7,11,5,3] [] [] t206606 = true := by
  decide +kernel
def t206605 : CertTree := (.conflictDup 1 4 6 9)
theorem t206605_ok : checkTreeNode 11 72 13 [4,2,12,9,1,0,7,11,5,3] [] [] t206605 = true := by
  decide +kernel
def t206604 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206604_ok : checkTreeNode 11 72 13 [4,2,0,9,1,0,7,11,5,3] [12] [] t206604 = true := by
  decide +kernel
def t206603 : CertTree := (.branch false t219680 [(2,t219681),(7,t219682)])
theorem t206603_ok : checkTreeNode 11 72 13 [4,2,0,9,1,11,7,0,5,3] [] [] t206603 = true := by
  dsimp only [t206603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219680_ok,t219681_ok,t219682_ok]
  decide +kernel
def t206602 : CertTree := (.conflictDup 2 4 7 10)
theorem t206602_ok : checkTreeNode 11 72 13 [4,2,11,9,1,0,7,12,5,3] [] [] t206602 = true := by
  decide +kernel
def t206601 : CertTree := (.conflictDup 2 4 4 7)
theorem t206601_ok : checkTreeNode 11 72 13 [4,2,11,9,1,12,7,0,5,3] [] [] t206601 = true := by
  decide +kernel
def t206600 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206600_ok : checkTreeNode 11 72 13 [4,2,11,9,1,0,7,0,5,3] [12] [] t206600 = true := by
  decide +kernel
def t206599 : CertTree := (.conflictDup 0 3 4 6)
theorem t206599_ok : checkTreeNode 11 72 13 [4,2,7,0,1,12,10,11,5,3] [] [] t206599 = true := by
  decide +kernel
def t206598 : CertTree := (.conflictDup 2 4 7 10)
theorem t206598_ok : checkTreeNode 11 72 13 [4,2,7,12,1,0,10,11,5,3] [] [] t206598 = true := by
  decide +kernel
def t206597 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t206597_ok : checkTreeNode 11 72 13 [4,2,7,0,1,0,10,11,5,3] [12] [] t206597 = true := by
  decide +kernel
def t206596 : CertTree := (.branch false t219677 [(2,t219678),(3,t219679)])
theorem t206596_ok : checkTreeNode 11 72 13 [4,2,0,0,1,8,11,5,7,3] [] [] t206596 = true := by
  dsimp only [t206596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219677_ok,t219678_ok,t219679_ok]
  decide +kernel
def t206595 : CertTree := (.branch false t219674 [(2,t219675),(5,t219676)])
theorem t206595_ok : checkTreeNode 11 72 13 [4,2,0,8,1,0,11,5,7,3] [] [] t206595 = true := by
  dsimp only [t206595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219674_ok,t219675_ok,t219676_ok]
  decide +kernel
def t206594 : CertTree := (.advance 7 9 t219673)
theorem t206594_ok : checkTreeNode 11 72 13 [4,2,0,9,1,0,7,5,8,3] [] [] t206594 = true := by
  dsimp only [t206594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219673_ok]
  decide +kernel
def t206593 : CertTree := (.branch false t219670 [(2,t219671),(6,t219672)])
theorem t206593_ok : checkTreeNode 11 72 13 [4,2,0,10,1,7,0,5,9,3] [] [] t206593 = true := by
  dsimp only [t206593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219670_ok,t219671_ok,t219672_ok]
  decide +kernel
def t206592 : CertTree := (.conflictDup 5 7 7 10)
theorem t206592_ok : checkTreeNode 11 72 13 [4,2,0,9,1,7,12,5,11,3] [] [] t206592 = true := by
  decide +kernel
def t206591 : CertTree := (.conflictDup 1 3 8 10)
theorem t206591_ok : checkTreeNode 11 72 13 [4,2,12,9,1,7,0,5,11,3] [] [] t206591 = true := by
  decide +kernel
def t206590 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t206590_ok : checkTreeNode 11 72 13 [4,2,0,9,1,7,0,5,11,3] [12] [] t206590 = true := by
  decide +kernel
def t206589 : CertTree := (.branch false t219667 [(2,t219668),(6,t219669)])
theorem t206589_ok : checkTreeNode 11 72 13 [4,2,0,7,1,10,0,5,9,3] [] [] t206589 = true := by
  dsimp only [t206589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219667_ok,t219668_ok,t219669_ok]
  decide +kernel
def t206588 : CertTree := (.advance 8 10 t219666)
theorem t206588_ok : checkTreeNode 11 72 13 [4,2,0,7,1,11,9,5,10,3] [] [] t206588 = true := by
  dsimp only [t206588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219666_ok]
  decide +kernel
def t206587 : CertTree := (.conflictDup 4 7 7 10)
theorem t206587_ok : checkTreeNode 11 72 13 [4,2,0,7,1,10,9,5,12,3] [] [] t206587 = true := by
  decide +kernel
def t206586 : CertTree := (.conflictDup 1 3 6 8)
theorem t206586_ok : checkTreeNode 11 72 13 [4,2,12,7,1,10,9,5,0,3] [] [] t206586 = true := by
  decide +kernel
def t206585 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206585_ok : checkTreeNode 11 72 13 [4,2,0,7,1,10,9,5,0,3] [12] [] t206585 = true := by
  decide +kernel
def t206584 : CertTree := (.conflictDup 3 6 6 8)
theorem t206584_ok : checkTreeNode 11 72 13 [4,2,0,7,1,9,12,5,11,3] [] [] t206584 = true := by
  decide +kernel
def t206583 : CertTree := (.conflictDup 1 3 8 10)
theorem t206583_ok : checkTreeNode 11 72 13 [4,2,12,7,1,9,0,5,11,3] [] [] t206583 = true := by
  decide +kernel
def t206582 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t206582_ok : checkTreeNode 11 72 13 [4,2,0,7,1,9,0,5,11,3] [12] [] t206582 = true := by
  decide +kernel
def t206581 : CertTree := (.conflictDup 5 7 7 10)
theorem t206581_ok : checkTreeNode 11 72 13 [4,2,0,7,1,9,11,5,12,3] [] [] t206581 = true := by
  decide +kernel
def t206580 : CertTree := (.conflictDup 0 4 5 8)
theorem t206580_ok : checkTreeNode 11 72 13 [4,2,12,7,1,9,11,5,0,3] [] [] t206580 = true := by
  decide +kernel
def t206579 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t206579_ok : checkTreeNode 11 72 13 [4,2,0,7,1,9,11,5,0,3] [12] [] t206579 = true := by
  decide +kernel
def t181955 : CertTree := (.advance 7 9 t206614)
theorem t181955_ok : checkTreeNode 11 72 12 [4,2,0,0,1,10,9,7,5,3] [] [] t181955 = true := by
  dsimp only [t181955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206614_ok]
  decide +kernel
def t181954 : CertTree := (.advance 7 9 t206613)
theorem t181954_ok : checkTreeNode 11 72 12 [4,2,0,10,1,0,9,7,5,3] [] [] t181954 = true := by
  dsimp only [t181954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206613_ok]
  decide +kernel
def t181953 : CertTree := (.advance 7 9 t206612)
theorem t181953_ok : checkTreeNode 11 72 12 [4,2,0,0,1,9,11,7,5,3] [] [] t181953 = true := by
  dsimp only [t181953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206612_ok]
  decide +kernel
def t181952 : CertTree := (.conflictDup 3 5 7 9)
theorem t181952_ok : checkTreeNode 11 72 12 [4,2,0,11,1,9,0,7,5,3] [] [] t181952 = true := by
  decide +kernel
def t181951 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t181951_ok : checkTreeNode 11 72 12 [4,2,11,0,1,9,0,7,5,3] [] [] t181951 = true := by
  decide +kernel
def t181950 : CertTree := (.dual 16 [(1,p 0x1524e612728d34518828c2),(2,p 0x939c58e18c4),(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t181950_ok : checkTreeNode 11 72 12 [4,2,0,0,1,9,0,7,5,3] [11] [] t181950 = true := by
  decide +kernel
def t181949 : CertTree := (.advance 7 9 t206611)
theorem t181949_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,11,7,5,3] [] [] t181949 = true := by
  dsimp only [t181949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206611_ok]
  decide +kernel
def t181948 : CertTree := (.conflictDup 4 6 7 9)
theorem t181948_ok : checkTreeNode 11 72 12 [4,2,0,9,1,11,0,7,5,3] [] [] t181948 = true := by
  decide +kernel
def t181947 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t181947_ok : checkTreeNode 11 72 12 [4,2,11,9,1,0,0,7,5,3] [] [] t181947 = true := by
  decide +kernel
def t181946 : CertTree := (.dual 10000 [(3333,p 0x22318c1c318818c2),(3334,p 0x1e318c)] [])
theorem t181946_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,0,7,5,3] [11] [] t181946 = true := by
  decide +kernel
def t181945 : CertTree := (.branch false t206608 [(2,t206609),(5,t206610)])
theorem t181945_ok : checkTreeNode 11 72 12 [4,2,0,10,1,0,7,9,5,3] [] [] t181945 = true := by
  dsimp only [t181945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206608_ok,t206609_ok,t206610_ok]
  decide +kernel
def t181944 : CertTree := (.conflictDup 5 7 7 9)
theorem t181944_ok : checkTreeNode 11 72 12 [4,2,0,0,1,9,7,11,5,3] [] [] t181944 = true := by
  decide +kernel
def t181943 : CertTree := (.advance 3 5 t206607)
theorem t181943_ok : checkTreeNode 11 72 12 [4,2,0,11,1,9,7,0,5,3] [] [] t181943 = true := by
  dsimp only [t181943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206607_ok]
  decide +kernel
def t181942 : CertTree := (.conflictDup 0 3 4 7)
theorem t181942_ok : checkTreeNode 11 72 12 [4,2,11,0,1,9,7,0,5,3] [] [] t181942 = true := by
  decide +kernel
def t181941 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t181941_ok : checkTreeNode 11 72 12 [4,2,0,0,1,9,7,0,5,3] [11] [] t181941 = true := by
  decide +kernel
def t181940 : CertTree := (.branch false t206604 [(2,t206605),(5,t206606)])
theorem t181940_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,7,11,5,3] [] [] t181940 = true := by
  dsimp only [t181940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206604_ok,t206605_ok,t206606_ok]
  decide +kernel
def t181939 : CertTree := (.advance 4 6 t206603)
theorem t181939_ok : checkTreeNode 11 72 12 [4,2,0,9,1,11,7,0,5,3] [] [] t181939 = true := by
  dsimp only [t181939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206603_ok]
  decide +kernel
def t181938 : CertTree := (.branch false t206600 [(5,t206601),(7,t206602)])
theorem t181938_ok : checkTreeNode 11 72 12 [4,2,11,9,1,0,7,0,5,3] [] [] t181938 = true := by
  dsimp only [t181938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206600_ok,t206601_ok,t206602_ok]
  decide +kernel
def t181937 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181937_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,7,0,5,3] [11] [] t181937 = true := by
  decide +kernel
def t181936 : CertTree := (.branch false t206597 [(3,t206598),(5,t206599)])
theorem t181936_ok : checkTreeNode 11 72 12 [4,2,7,0,1,0,10,11,5,3] [] [] t181936 = true := by
  dsimp only [t181936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206597_ok,t206598_ok,t206599_ok]
  decide +kernel
def t181935 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t181935_ok : checkTreeNode 11 72 12 [4,2,7,0,1,11,10,0,5,3] [] [] t181935 = true := by
  decide +kernel
def t181934 : CertTree := (.dual 10000 [(294,p 0x1529071e398a),(1471,p 0x1521071e398a),(588,p 0x29081e318a),(294,p 0x9420318c),(882,p 0x318c)] [])
theorem t181934_ok : checkTreeNode 11 72 12 [4,2,7,11,1,0,10,0,5,3] [] [] t181934 = true := by
  decide +kernel
def t181933 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t181933_ok : checkTreeNode 11 72 12 [4,2,7,0,1,0,10,0,5,3] [11] [] t181933 = true := by
  decide +kernel
def t181932 : CertTree := (.advance 7 9 t206596)
theorem t181932_ok : checkTreeNode 11 72 12 [4,2,0,0,1,8,11,5,7,3] [] [] t181932 = true := by
  dsimp only [t181932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206596_ok]
  decide +kernel
def t181931 : CertTree := (.conflictDup 3 5 7 9)
theorem t181931_ok : checkTreeNode 11 72 12 [4,2,0,11,1,8,0,5,7,3] [] [] t181931 = true := by
  decide +kernel
def t181930 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t181930_ok : checkTreeNode 11 72 12 [4,2,11,0,1,8,0,5,7,3] [] [] t181930 = true := by
  decide +kernel
def t181929 : CertTree := (.dual 16 [(1,p 0x1524e612728d34518828c2),(2,p 0x939c58e18c4),(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t181929_ok : checkTreeNode 11 72 12 [4,2,0,0,1,8,0,5,7,3] [11] [] t181929 = true := by
  decide +kernel
def t181928 : CertTree := (.advance 7 9 t206595)
theorem t181928_ok : checkTreeNode 11 72 12 [4,2,0,8,1,0,11,5,7,3] [] [] t181928 = true := by
  dsimp only [t181928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206595_ok]
  decide +kernel
def t181927 : CertTree := (.conflictDup 4 6 7 9)
theorem t181927_ok : checkTreeNode 11 72 12 [4,2,0,8,1,11,0,5,7,3] [] [] t181927 = true := by
  decide +kernel
def t181926 : CertTree := (.dual 3 [(1,p 0x133463143188)] [])
theorem t181926_ok : checkTreeNode 11 72 12 [4,2,11,8,1,0,0,5,7,3] [] [] t181926 = true := by
  decide +kernel
def t181925 : CertTree := (.dual 16 [(1,p 0x154c9314318834518828c2),(2,p 0x4cd18c50e18c4),(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t181925_ok : checkTreeNode 11 72 12 [4,2,0,8,1,0,0,5,7,3] [11] [] t181925 = true := by
  decide +kernel
def t181924 : CertTree := (.advance 6 8 t206594)
theorem t181924_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,7,5,8,3] [] [] t181924 = true := by
  dsimp only [t181924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206594_ok]
  decide +kernel
def t181923 : CertTree := (.conflictDup 5 7 7 10)
theorem t181923_ok : checkTreeNode 11 72 12 [4,2,0,8,1,11,7,5,10,3] [] [] t181923 = true := by
  decide +kernel
def t181922 : CertTree := (.conflictDup 1 3 8 10)
theorem t181922_ok : checkTreeNode 11 72 12 [4,2,11,8,1,0,7,5,10,3] [] [] t181922 = true := by
  decide +kernel
def t181921 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181921_ok : checkTreeNode 11 72 12 [4,2,0,8,1,0,7,5,10,3] [11] [] t181921 = true := by
  decide +kernel
def t181920 : CertTree := (.advance 8 10 t206593)
theorem t181920_ok : checkTreeNode 11 72 12 [4,2,0,10,1,7,0,5,9,3] [] [] t181920 = true := by
  dsimp only [t181920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206593_ok]
  decide +kernel
def t181919 : CertTree := (.branch false t206590 [(2,t206591),(6,t206592)])
theorem t181919_ok : checkTreeNode 11 72 12 [4,2,0,9,1,7,0,5,11,3] [] [] t181919 = true := by
  dsimp only [t181919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206590_ok,t206591_ok,t206592_ok]
  decide +kernel
def t181918 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t181918_ok : checkTreeNode 11 72 12 [4,2,0,9,1,7,11,5,0,3] [] [] t181918 = true := by
  decide +kernel
def t181917 : CertTree := (.conflictDup 0 3 3 6)
theorem t181917_ok : checkTreeNode 11 72 12 [4,2,11,9,1,7,0,5,0,3] [] [] t181917 = true := by
  decide +kernel
def t181916 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t181916_ok : checkTreeNode 11 72 12 [4,2,0,9,1,7,0,5,0,3] [11] [] t181916 = true := by
  decide +kernel
def t181915 : CertTree := (.conflictDup 4 6 8 10)
theorem t181915_ok : checkTreeNode 11 72 12 [4,2,0,7,1,11,10,5,9,3] [] [] t181915 = true := by
  decide +kernel
def t181914 : CertTree := (.conflictDup 0 3 7 10)
theorem t181914_ok : checkTreeNode 11 72 12 [4,2,11,7,1,0,10,5,9,3] [] [] t181914 = true := by
  decide +kernel
def t181913 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181913_ok : checkTreeNode 11 72 12 [4,2,0,7,1,0,10,5,9,3] [11] [] t181913 = true := by
  decide +kernel
def t181912 : CertTree := (.advance 8 10 t206589)
theorem t181912_ok : checkTreeNode 11 72 12 [4,2,0,7,1,10,0,5,9,3] [] [] t181912 = true := by
  dsimp only [t181912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206589_ok]
  decide +kernel
def t181911 : CertTree := (.advance 4 6 t206588)
theorem t181911_ok : checkTreeNode 11 72 12 [4,2,0,7,1,11,9,5,10,3] [] [] t181911 = true := by
  dsimp only [t181911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206588_ok]
  decide +kernel
def t181910 : CertTree := (.conflictDup 1 3 8 10)
theorem t181910_ok : checkTreeNode 11 72 12 [4,2,11,7,1,0,9,5,10,3] [] [] t181910 = true := by
  decide +kernel
def t181909 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181909_ok : checkTreeNode 11 72 12 [4,2,0,7,1,0,9,5,10,3] [11] [] t181909 = true := by
  decide +kernel
def t181908 : CertTree := (.branch false t206585 [(2,t206586),(8,t206587)])
theorem t181908_ok : checkTreeNode 11 72 12 [4,2,0,7,1,10,9,5,0,3] [] [] t181908 = true := by
  dsimp only [t181908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206585_ok,t206586_ok,t206587_ok]
  decide +kernel
def t181907 : CertTree := (.branch false t206582 [(2,t206583),(6,t206584)])
theorem t181907_ok : checkTreeNode 11 72 12 [4,2,0,7,1,9,0,5,11,3] [] [] t181907 = true := by
  dsimp only [t181907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206582_ok,t206583_ok,t206584_ok]
  decide +kernel
def t181906 : CertTree := (.branch false t206579 [(2,t206580),(8,t206581)])
theorem t181906_ok : checkTreeNode 11 72 12 [4,2,0,7,1,9,11,5,0,3] [] [] t181906 = true := by
  dsimp only [t181906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206579_ok,t206580_ok,t206581_ok]
  decide +kernel
def t181905 : CertTree := (.conflictDup 0 3 3 6)
theorem t181905_ok : checkTreeNode 11 72 12 [4,2,11,7,1,9,0,5,0,3] [] [] t181905 = true := by
  decide +kernel
def t181904 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t181904_ok : checkTreeNode 11 72 12 [4,2,0,7,1,9,0,5,0,3] [11] [] t181904 = true := by
  decide +kernel
def t148620 : CertTree := (.advance 4 6 t181955)
theorem t148620_ok : checkTreeNode 11 72 11 [4,2,0,0,1,10,9,7,5,3] [] [] t148620 = true := by
  dsimp only [t148620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181955_ok]
  decide +kernel
def t148619 : CertTree := (.advance 3 5 t181954)
theorem t148619_ok : checkTreeNode 11 72 11 [4,2,0,10,1,0,9,7,5,3] [] [] t148619 = true := by
  dsimp only [t148619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181954_ok]
  decide +kernel
def t148618 : CertTree := (.conflictDup 1 3 7 9)
theorem t148618_ok : checkTreeNode 11 72 11 [4,2,10,0,1,0,9,7,5,3] [] [] t148618 = true := by
  decide +kernel
def t148617 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148617_ok : checkTreeNode 11 72 11 [4,2,0,0,1,0,9,7,5,3] [10] [] t148617 = true := by
  decide +kernel
def t148616 : CertTree := (.branch false t181950 [(2,t181951),(3,t181952),(6,t181953)])
theorem t148616_ok : checkTreeNode 11 72 11 [4,2,0,0,1,9,0,7,5,3] [] [] t148616 = true := by
  dsimp only [t148616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181950_ok,t181951_ok,t181952_ok,t181953_ok]
  decide +kernel
def t148615 : CertTree := (.branch false t181946 [(2,t181947),(5,t181948),(6,t181949)])
theorem t148615_ok : checkTreeNode 11 72 11 [4,2,0,9,1,0,0,7,5,3] [] [] t148615 = true := by
  dsimp only [t148615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181946_ok,t181947_ok,t181948_ok,t181949_ok]
  decide +kernel
def t148614 : CertTree := (.conflictDup 5 7 7 10)
theorem t148614_ok : checkTreeNode 11 72 11 [4,2,0,0,1,10,7,9,5,3] [] [] t148614 = true := by
  decide +kernel
def t148613 : CertTree := (.advance 3 5 t181945)
theorem t148613_ok : checkTreeNode 11 72 11 [4,2,0,10,1,0,7,9,5,3] [] [] t148613 = true := by
  dsimp only [t148613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181945_ok]
  decide +kernel
def t148612 : CertTree := (.conflictDup 0 3 6 8)
theorem t148612_ok : checkTreeNode 11 72 11 [4,2,10,0,1,0,7,9,5,3] [] [] t148612 = true := by
  decide +kernel
def t148611 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148611_ok : checkTreeNode 11 72 11 [4,2,0,0,1,0,7,9,5,3] [10] [] t148611 = true := by
  decide +kernel
def t148610 : CertTree := (.branch false t181941 [(2,t181942),(3,t181943),(7,t181944)])
theorem t148610_ok : checkTreeNode 11 72 11 [4,2,0,0,1,9,7,0,5,3] [] [] t148610 = true := by
  dsimp only [t148610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181941_ok,t181942_ok,t181943_ok,t181944_ok]
  decide +kernel
def t148609 : CertTree := (.branch false t181937 [(2,t181938),(5,t181939),(7,t181940)])
theorem t148609_ok : checkTreeNode 11 72 11 [4,2,0,9,1,0,7,0,5,3] [] [] t148609 = true := by
  dsimp only [t148609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181937_ok,t181938_ok,t181939_ok,t181940_ok]
  decide +kernel
def t148608 : CertTree := (.conflictDup 0 3 7 9)
theorem t148608_ok : checkTreeNode 11 72 11 [4,2,9,0,1,0,7,10,5,3] [] [] t148608 = true := by
  decide +kernel
def t148607 : CertTree := (.conflictDup 1 3 4 6)
theorem t148607_ok : checkTreeNode 11 72 11 [4,2,9,0,1,10,7,0,5,3] [] [] t148607 = true := by
  decide +kernel
def t148606 : CertTree := (.conflictDup 1 3 3 5)
theorem t148606_ok : checkTreeNode 11 72 11 [4,2,9,10,1,0,7,0,5,3] [] [] t148606 = true := by
  decide +kernel
def t148605 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t148605_ok : checkTreeNode 11 72 11 [4,2,9,0,1,0,7,0,5,3] [10] [] t148605 = true := by
  decide +kernel
def t148604 : CertTree := (.dual 2 [(1,p 0xf3463142908)] [])
theorem t148604_ok : checkTreeNode 11 72 11 [4,2,7,0,1,0,0,10,5,3] [] [] t148604 = true := by
  decide +kernel
def t148603 : CertTree := (.branch false t181933 [(3,t181934),(5,t181935),(7,t181936)])
theorem t148603_ok : checkTreeNode 11 72 11 [4,2,7,0,1,0,10,0,5,3] [] [] t148603 = true := by
  dsimp only [t148603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181933_ok,t181934_ok,t181935_ok,t181936_ok]
  decide +kernel
def t148602 : CertTree := (.dual 2 [(1,p 0x4c739c2908)] [])
theorem t148602_ok : checkTreeNode 11 72 11 [4,2,7,0,1,10,0,0,5,3] [] [] t148602 = true := by
  decide +kernel
def t148601 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t148601_ok : checkTreeNode 11 72 11 [4,2,7,10,1,0,0,0,5,3] [] [] t148601 = true := by
  decide +kernel
def t148600 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t148600_ok : checkTreeNode 11 72 11 [4,2,7,0,1,0,0,0,5,3] [10] [] t148600 = true := by
  decide +kernel
def t148599 : CertTree := (.branch false t181929 [(2,t181930),(3,t181931),(6,t181932)])
theorem t148599_ok : checkTreeNode 11 72 11 [4,2,0,0,1,8,0,5,7,3] [] [] t148599 = true := by
  dsimp only [t148599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181929_ok,t181930_ok,t181931_ok,t181932_ok]
  decide +kernel
def t148598 : CertTree := (.branch false t181925 [(2,t181926),(5,t181927),(6,t181928)])
theorem t148598_ok : checkTreeNode 11 72 11 [4,2,0,8,1,0,0,5,7,3] [] [] t148598 = true := by
  dsimp only [t148598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181925_ok,t181926_ok,t181927_ok,t181928_ok]
  decide +kernel
def t148597 : CertTree := (.advance 8 10 t181924)
theorem t148597_ok : checkTreeNode 11 72 11 [4,2,0,9,1,0,7,5,8,3] [] [] t148597 = true := by
  dsimp only [t148597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181924_ok]
  decide +kernel
def t148596 : CertTree := (.conflictDup 5 7 7 9)
theorem t148596_ok : checkTreeNode 11 72 11 [4,2,0,0,1,8,7,5,10,3] [] [] t148596 = true := by
  decide +kernel
def t148595 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t148595_ok : checkTreeNode 11 72 11 [4,2,0,10,1,8,7,5,0,3] [] [] t148595 = true := by
  decide +kernel
def t148594 : CertTree := (.conflictDup 1 3 6 8)
theorem t148594_ok : checkTreeNode 11 72 11 [4,2,10,0,1,8,7,5,0,3] [] [] t148594 = true := by
  decide +kernel
def t148593 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148593_ok : checkTreeNode 11 72 11 [4,2,0,0,1,8,7,5,0,3] [10] [] t148593 = true := by
  decide +kernel
def t148592 : CertTree := (.branch false t181921 [(2,t181922),(5,t181923)])
theorem t148592_ok : checkTreeNode 11 72 11 [4,2,0,8,1,0,7,5,10,3] [] [] t148592 = true := by
  dsimp only [t148592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181921_ok,t181922_ok,t181923_ok]
  decide +kernel
def t148591 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t148591_ok : checkTreeNode 11 72 11 [4,2,0,8,1,10,7,5,0,3] [] [] t148591 = true := by
  decide +kernel
def t148590 : CertTree := (.conflictDup 1 3 6 8)
theorem t148590_ok : checkTreeNode 11 72 11 [4,2,10,8,1,0,7,5,0,3] [] [] t148590 = true := by
  decide +kernel
def t148589 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148589_ok : checkTreeNode 11 72 11 [4,2,0,8,1,0,7,5,0,3] [10] [] t148589 = true := by
  decide +kernel
def t148588 : CertTree := (.conflictDup 5 7 7 10)
theorem t148588_ok : checkTreeNode 11 72 11 [4,2,0,0,1,7,10,5,9,3] [] [] t148588 = true := by
  decide +kernel
def t148587 : CertTree := (.advance 3 5 t181920)
theorem t148587_ok : checkTreeNode 11 72 11 [4,2,0,10,1,7,0,5,9,3] [] [] t148587 = true := by
  dsimp only [t148587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181920_ok]
  decide +kernel
def t148586 : CertTree := (.conflictDup 1 3 8 10)
theorem t148586_ok : checkTreeNode 11 72 11 [4,2,10,0,1,7,0,5,9,3] [] [] t148586 = true := by
  decide +kernel
def t148585 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148585_ok : checkTreeNode 11 72 11 [4,2,0,0,1,7,0,5,9,3] [10] [] t148585 = true := by
  decide +kernel
def t148584 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t148584_ok : checkTreeNode 11 72 11 [4,2,0,0,1,7,9,5,10,3] [] [] t148584 = true := by
  decide +kernel
def t148583 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t148583_ok : checkTreeNode 11 72 11 [4,2,0,10,1,7,9,5,0,3] [] [] t148583 = true := by
  decide +kernel
def t148582 : CertTree := (.conflictDup 0 3 5 7)
theorem t148582_ok : checkTreeNode 11 72 11 [4,2,10,0,1,7,9,5,0,3] [] [] t148582 = true := by
  decide +kernel
def t148581 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148581_ok : checkTreeNode 11 72 11 [4,2,0,0,1,7,9,5,0,3] [10] [] t148581 = true := by
  decide +kernel
def t148580 : CertTree := (.branch false t181916 [(2,t181917),(6,t181918),(8,t181919)])
theorem t148580_ok : checkTreeNode 11 72 11 [4,2,0,9,1,7,0,5,0,3] [] [] t148580 = true := by
  dsimp only [t148580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181916_ok,t181917_ok,t181918_ok,t181919_ok]
  decide +kernel
def t148579 : CertTree := (.conflictDup 0 3 7 9)
theorem t148579_ok : checkTreeNode 11 72 11 [4,2,9,0,1,7,0,5,10,3] [] [] t148579 = true := by
  decide +kernel
def t148578 : CertTree := (.conflictDup 0 3 6 8)
theorem t148578_ok : checkTreeNode 11 72 11 [4,2,9,0,1,7,10,5,0,3] [] [] t148578 = true := by
  decide +kernel
def t148577 : CertTree := (.conflictDup 1 3 3 5)
theorem t148577_ok : checkTreeNode 11 72 11 [4,2,9,10,1,7,0,5,0,3] [] [] t148577 = true := by
  decide +kernel
def t148576 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148576_ok : checkTreeNode 11 72 11 [4,2,9,0,1,7,0,5,0,3] [10] [] t148576 = true := by
  decide +kernel
def t148575 : CertTree := (.branch false t181913 [(2,t181914),(5,t181915)])
theorem t148575_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,10,5,9,3] [] [] t148575 = true := by
  dsimp only [t148575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181913_ok,t181914_ok,t181915_ok]
  decide +kernel
def t148574 : CertTree := (.advance 4 6 t181912)
theorem t148574_ok : checkTreeNode 11 72 11 [4,2,0,7,1,10,0,5,9,3] [] [] t148574 = true := by
  dsimp only [t148574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181912_ok]
  decide +kernel
def t148573 : CertTree := (.conflictDup 1 3 8 10)
theorem t148573_ok : checkTreeNode 11 72 11 [4,2,10,7,1,0,0,5,9,3] [] [] t148573 = true := by
  decide +kernel
def t148572 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148572_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,0,5,9,3] [10] [] t148572 = true := by
  decide +kernel
def t148571 : CertTree := (.branch false t181909 [(2,t181910),(5,t181911)])
theorem t148571_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,9,5,10,3] [] [] t148571 = true := by
  dsimp only [t148571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181909_ok,t181910_ok,t181911_ok]
  decide +kernel
def t148570 : CertTree := (.advance 4 6 t181908)
theorem t148570_ok : checkTreeNode 11 72 11 [4,2,0,7,1,10,9,5,0,3] [] [] t148570 = true := by
  dsimp only [t148570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181908_ok]
  decide +kernel
def t148569 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t148569_ok : checkTreeNode 11 72 11 [4,2,10,7,1,0,9,5,0,3] [] [] t148569 = true := by
  decide +kernel
def t148568 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148568_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,9,5,0,3] [10] [] t148568 = true := by
  decide +kernel
def t148567 : CertTree := (.branch false t181904 [(2,t181905),(6,t181906),(8,t181907)])
theorem t148567_ok : checkTreeNode 11 72 11 [4,2,0,7,1,9,0,5,0,3] [] [] t148567 = true := by
  dsimp only [t148567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181904_ok,t181905_ok,t181906_ok,t181907_ok]
  decide +kernel
def t109271 : CertTree := (.branch false t148617 [(2,t148618),(3,t148619),(5,t148620)])
theorem t109271_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,9,7,5,3] [] [] t109271 = true := by
  dsimp only [t109271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148617_ok,t148618_ok,t148619_ok,t148620_ok]
  decide +kernel
def t109270 : CertTree := (.advance 4 6 t148616)
theorem t109270_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,0,7,5,3] [] [] t109270 = true := by
  dsimp only [t109270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148616_ok]
  decide +kernel
def t109269 : CertTree := (.advance 3 5 t148615)
theorem t109269_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,0,7,5,3] [] [] t109269 = true := by
  dsimp only [t109269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148615_ok]
  decide +kernel
def t109268 : CertTree := (.conflictDup 0 3 7 10)
theorem t109268_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,0,7,5,3] [] [] t109268 = true := by
  decide +kernel
def t109267 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t109267_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,0,7,5,3] [9] [] t109267 = true := by
  decide +kernel
def t109266 : CertTree := (.branch false t148611 [(2,t148612),(3,t148613),(5,t148614)])
theorem t109266_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,7,9,5,3] [] [] t109266 = true := by
  dsimp only [t109266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148611_ok,t148612_ok,t148613_ok,t148614_ok]
  decide +kernel
def t109265 : CertTree := (.advance 4 6 t148610)
theorem t109265_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,7,0,5,3] [] [] t109265 = true := by
  dsimp only [t109265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148610_ok]
  decide +kernel
def t109264 : CertTree := (.advance 3 5 t148609)
theorem t109264_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,7,0,5,3] [] [] t109264 = true := by
  dsimp only [t109264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148609_ok]
  decide +kernel
def t109263 : CertTree := (.branch false t148605 [(3,t148606),(5,t148607),(7,t148608)])
theorem t109263_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,7,0,5,3] [] [] t109263 = true := by
  dsimp only [t109263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148605_ok,t148606_ok,t148607_ok,t148608_ok]
  decide +kernel
def t109262 : CertTree := (.dual 10000 [(526,p 0x54a41c890628f2c518828c2),(527,p 0x54a41c78e628d2c318818c2),(526,p 0x54941c78e628b2c318818c2)] [])
theorem t109262_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,7,0,5,3] [9] [] t109262 = true := by
  decide +kernel
def t109261 : CertTree := (.branch false t148600 [(3,t148601),(5,t148602),(6,t148603),(7,t148604)])
theorem t109261_ok : checkTreeNode 11 72 10 [4,2,7,0,1,0,0,0,5,3] [] [] t109261 = true := by
  dsimp only [t109261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148600_ok,t148601_ok,t148602_ok,t148603_ok,t148604_ok]
  decide +kernel
def t109260 : CertTree := (.conflictDup 4 6 8 10)
theorem t109260_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,8,5,7,3] [] [] t109260 = true := by
  decide +kernel
def t109259 : CertTree := (.conflictDup 3 5 8 10)
theorem t109259_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,8,5,7,3] [] [] t109259 = true := by
  decide +kernel
def t109258 : CertTree := (.conflictDup 0 3 7 10)
theorem t109258_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,8,5,7,3] [] [] t109258 = true := by
  decide +kernel
def t109257 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109257_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,8,5,7,3] [9] [] t109257 = true := by
  decide +kernel
def t109256 : CertTree := (.advance 8 10 t148599)
theorem t109256_ok : checkTreeNode 11 72 10 [4,2,0,0,1,8,0,5,7,3] [] [] t109256 = true := by
  dsimp only [t109256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148599_ok]
  decide +kernel
def t109255 : CertTree := (.advance 8 10 t148598)
theorem t109255_ok : checkTreeNode 11 72 10 [4,2,0,8,1,0,0,5,7,3] [] [] t109255 = true := by
  dsimp only [t109255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148598_ok]
  decide +kernel
def t109254 : CertTree := (.conflictDup 5 7 7 10)
theorem t109254_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,7,5,8,3] [] [] t109254 = true := by
  decide +kernel
def t109253 : CertTree := (.advance 3 5 t148597)
theorem t109253_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,7,5,8,3] [] [] t109253 = true := by
  dsimp only [t109253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148597_ok]
  decide +kernel
def t109252 : CertTree := (.conflictDup 1 3 8 10)
theorem t109252_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,7,5,8,3] [] [] t109252 = true := by
  decide +kernel
def t109251 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109251_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,7,5,8,3] [9] [] t109251 = true := by
  decide +kernel
def t109250 : CertTree := (.branch false t148593 [(2,t148594),(3,t148595),(8,t148596)])
theorem t109250_ok : checkTreeNode 11 72 10 [4,2,0,0,1,8,7,5,0,3] [] [] t109250 = true := by
  dsimp only [t109250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148593_ok,t148594_ok,t148595_ok,t148596_ok]
  decide +kernel
def t109249 : CertTree := (.branch false t148589 [(2,t148590),(5,t148591),(8,t148592)])
theorem t109249_ok : checkTreeNode 11 72 10 [4,2,0,8,1,0,7,5,0,3] [] [] t109249 = true := by
  dsimp only [t109249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148589_ok,t148590_ok,t148591_ok,t148592_ok]
  decide +kernel
def t109248 : CertTree := (.conflictDup 6 8 8 10)
theorem t109248_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,7,5,9,3] [] [] t109248 = true := by
  decide +kernel
def t109247 : CertTree := (.conflictDup 1 3 4 6)
theorem t109247_ok : checkTreeNode 11 72 10 [4,2,8,0,1,9,7,5,0,3] [] [] t109247 = true := by
  decide +kernel
def t109246 : CertTree := (.conflictDup 1 3 3 5)
theorem t109246_ok : checkTreeNode 11 72 10 [4,2,8,9,1,0,7,5,0,3] [] [] t109246 = true := by
  decide +kernel
def t109245 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t109245_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,7,5,0,3] [9] [] t109245 = true := by
  decide +kernel
def t109244 : CertTree := (.branch false t148585 [(2,t148586),(3,t148587),(6,t148588)])
theorem t109244_ok : checkTreeNode 11 72 10 [4,2,0,0,1,7,0,5,9,3] [] [] t109244 = true := by
  dsimp only [t109244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148585_ok,t148586_ok,t148587_ok,t148588_ok]
  decide +kernel
def t109243 : CertTree := (.branch false t148581 [(2,t148582),(3,t148583),(8,t148584)])
theorem t109243_ok : checkTreeNode 11 72 10 [4,2,0,0,1,7,9,5,0,3] [] [] t109243 = true := by
  dsimp only [t109243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148581_ok,t148582_ok,t148583_ok,t148584_ok]
  decide +kernel
def t109242 : CertTree := (.advance 3 5 t148580)
theorem t109242_ok : checkTreeNode 11 72 10 [4,2,0,9,1,7,0,5,0,3] [] [] t109242 = true := by
  dsimp only [t109242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148580_ok]
  decide +kernel
def t109241 : CertTree := (.branch false t148576 [(3,t148577),(6,t148578),(8,t148579)])
theorem t109241_ok : checkTreeNode 11 72 10 [4,2,9,0,1,7,0,5,0,3] [] [] t109241 = true := by
  dsimp only [t109241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148576_ok,t148577_ok,t148578_ok,t148579_ok]
  decide +kernel
def t109240 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t109240_ok : checkTreeNode 11 72 10 [4,2,0,0,1,7,0,5,0,3] [9] [] t109240 = true := by
  decide +kernel
def t109239 : CertTree := (.branch false t148572 [(2,t148573),(5,t148574),(6,t148575)])
theorem t109239_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,0,5,9,3] [] [] t109239 = true := by
  dsimp only [t109239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148572_ok,t148573_ok,t148574_ok,t148575_ok]
  decide +kernel
def t109238 : CertTree := (.branch false t148568 [(2,t148569),(5,t148570),(8,t148571)])
theorem t109238_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,9,5,0,3] [] [] t109238 = true := by
  dsimp only [t109238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148568_ok,t148569_ok,t148570_ok,t148571_ok]
  decide +kernel
def t109237 : CertTree := (.advance 4 6 t148567)
theorem t109237_ok : checkTreeNode 11 72 10 [4,2,0,7,1,9,0,5,0,3] [] [] t109237 = true := by
  dsimp only [t109237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148567_ok]
  decide +kernel
def t109236 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t109236_ok : checkTreeNode 11 72 10 [4,2,9,7,1,0,0,5,0,3] [] [] t109236 = true := by
  decide +kernel
def t109235 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t109235_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,0,5,0,3] [9] [] t109235 = true := by
  decide +kernel
def t69646 : CertTree := (.branch false t109267 [(2,t109268),(3,t109269),(5,t109270),(6,t109271)])
theorem t69646_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,0,7,5,3] [] [] t69646 = true := by
  dsimp only [t69646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109267_ok,t109268_ok,t109269_ok,t109270_ok,t109271_ok]
  decide +kernel
def t69645 : CertTree := (.branch false t109262 [(2,t109263),(3,t109264),(5,t109265),(7,t109266)])
theorem t69645_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,7,0,5,3] [] [] t69645 = true := by
  dsimp only [t69645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109262_ok,t109263_ok,t109264_ok,t109265_ok,t109266_ok]
  decide +kernel
def t69644 : CertTree := (.advance 1 3 t109261)
theorem t69644_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,0,0,5,3] [] [] t69644 = true := by
  dsimp only [t69644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109261_ok]
  decide +kernel
def t69643 : CertTree := (.branch false t109257 [(2,t109258),(3,t109259),(5,t109260)])
theorem t69643_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,8,5,7,3] [] [] t69643 = true := by
  dsimp only [t69643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109257_ok,t109258_ok,t109259_ok,t109260_ok]
  decide +kernel
def t69642 : CertTree := (.advance 4 6 t109256)
theorem t69642_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,0,5,7,3] [] [] t69642 = true := by
  dsimp only [t69642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109256_ok]
  decide +kernel
def t69641 : CertTree := (.advance 3 5 t109255)
theorem t69641_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,0,5,7,3] [] [] t69641 = true := by
  dsimp only [t69641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109255_ok]
  decide +kernel
def t69640 : CertTree := (.conflictDup 1 3 8 10)
theorem t69640_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,0,5,7,3] [] [] t69640 = true := by
  decide +kernel
def t69639 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69639_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,0,5,7,3] [8] [] t69639 = true := by
  decide +kernel
def t69638 : CertTree := (.branch false t109251 [(2,t109252),(3,t109253),(5,t109254)])
theorem t69638_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,7,5,8,3] [] [] t69638 = true := by
  dsimp only [t69638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109251_ok,t109252_ok,t109253_ok,t109254_ok]
  decide +kernel
def t69637 : CertTree := (.advance 4 6 t109250)
theorem t69637_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,7,5,0,3] [] [] t69637 = true := by
  dsimp only [t69637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109250_ok]
  decide +kernel
def t69636 : CertTree := (.advance 3 5 t109249)
theorem t69636_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,7,5,0,3] [] [] t69636 = true := by
  dsimp only [t69636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109249_ok]
  decide +kernel
def t69635 : CertTree := (.branch false t109245 [(3,t109246),(5,t109247),(8,t109248)])
theorem t69635_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,7,5,0,3] [] [] t69635 = true := by
  dsimp only [t69635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109245_ok,t109246_ok,t109247_ok,t109248_ok]
  decide +kernel
def t69634 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69634_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,7,5,0,3] [8] [] t69634 = true := by
  decide +kernel
def t69633 : CertTree := (.branch false t109240 [(2,t109241),(3,t109242),(6,t109243),(8,t109244)])
theorem t69633_ok : checkTreeNode 11 72 9 [4,2,0,0,1,7,0,5,0,3] [] [] t69633 = true := by
  dsimp only [t69633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109240_ok,t109241_ok,t109242_ok,t109243_ok,t109244_ok]
  decide +kernel
def t69632 : CertTree := (.branch false t109235 [(2,t109236),(5,t109237),(6,t109238),(8,t109239)])
theorem t69632_ok : checkTreeNode 11 72 9 [4,2,0,7,1,0,0,5,0,3] [] [] t69632 = true := by
  dsimp only [t69632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109235_ok,t109236_ok,t109237_ok,t109238_ok,t109239_ok]
  decide +kernel
def t69631 : CertTree := (.conflictDup 0 3 7 9)
theorem t69631_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,0,5,8,3] [] [] t69631 = true := by
  decide +kernel
def t69630 : CertTree := (.conflictDup 0 3 6 8)
theorem t69630_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,8,5,0,3] [] [] t69630 = true := by
  decide +kernel
def t69629 : CertTree := (.conflictDup 1 3 4 6)
theorem t69629_ok : checkTreeNode 11 72 9 [4,2,7,0,1,8,0,5,0,3] [] [] t69629 = true := by
  decide +kernel
def t69628 : CertTree := (.conflictDup 1 3 3 5)
theorem t69628_ok : checkTreeNode 11 72 9 [4,2,7,8,1,0,0,5,0,3] [] [] t69628 = true := by
  decide +kernel
def t69627 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69627_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,0,5,0,3] [8] [] t69627 = true := by
  decide +kernel
def t37735 : CertTree := (.advance 8 10 t69646)
theorem t37735_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,7,5,3] [] [] t37735 = true := by
  dsimp only [t37735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69646_ok]
  decide +kernel
def t37734 : CertTree := (.advance 8 10 t69645)
theorem t37734_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,7,0,5,3] [] [] t37734 = true := by
  dsimp only [t37734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69645_ok]
  decide +kernel
def t37733 : CertTree := (.conflictDup 4 6 8 10)
theorem t37733_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,0,0,5,3] [] [] t37733 = true := by
  decide +kernel
def t37732 : CertTree := (.conflictDup 3 5 8 10)
theorem t37732_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,0,0,5,3] [] [] t37732 = true := by
  decide +kernel
def t37731 : CertTree := (.advance 8 10 t69644)
theorem t37731_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,0,0,5,3] [] [] t37731 = true := by
  dsimp only [t37731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69644_ok]
  decide +kernel
def t37730 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37730_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,0,5,3] [7] [] t37730 = true := by
  decide +kernel
def t37729 : CertTree := (.branch false t69639 [(2,t69640),(3,t69641),(5,t69642),(6,t69643)])
theorem t37729_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,5,7,3] [] [] t37729 = true := by
  dsimp only [t37729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69639_ok,t69640_ok,t69641_ok,t69642_ok,t69643_ok]
  decide +kernel
def t37728 : CertTree := (.branch false t69634 [(2,t69635),(3,t69636),(5,t69637),(8,t69638)])
theorem t37728_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,7,5,0,3] [] [] t37728 = true := by
  dsimp only [t37728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69634_ok,t69635_ok,t69636_ok,t69637_ok,t69638_ok]
  decide +kernel
def t37727 : CertTree := (.advance 4 6 t69633)
theorem t37727_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,0,5,0,3] [] [] t37727 = true := by
  dsimp only [t37727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69633_ok]
  decide +kernel
def t37726 : CertTree := (.advance 3 5 t69632)
theorem t37726_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,0,5,0,3] [] [] t37726 = true := by
  dsimp only [t37726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69632_ok]
  decide +kernel
def t37725 : CertTree := (.branch false t69627 [(3,t69628),(5,t69629),(6,t69630),(8,t69631)])
theorem t37725_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,0,5,0,3] [] [] t37725 = true := by
  dsimp only [t37725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69627_ok,t69628_ok,t69629_ok,t69630_ok,t69631_ok]
  decide +kernel
def t37724 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t37724_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,5,0,3] [7] [] t37724 = true := by
  decide +kernel
def t17731 : CertTree := (.branch false t37730 [(2,t37731),(3,t37732),(5,t37733),(6,t37734),(7,t37735)])
theorem t17731_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,0,0,5,3] [] [] t17731 = true := by
  dsimp only [t17731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37730_ok,t37731_ok,t37732_ok,t37733_ok,t37734_ok,t37735_ok]
  decide +kernel
def t17730 : CertTree := (.branch false t37724 [(2,t37725),(3,t37726),(5,t37727),(6,t37728),(8,t37729)])
theorem t17730_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,0,5,0,3] [] [] t17730 = true := by
  dsimp only [t17730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37724_ok,t37725_ok,t37726_ok,t37727_ok,t37728_ok,t37729_ok]
  decide +kernel
def t6741 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t6741_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,0,0,2] [5] [] t6741 = true := by
  decide +kernel
def t6320 : CertTree := (.advance 0 2 t17731)
theorem t6320_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,0,5,3] [] [] t6320 = true := by
  dsimp only [t6320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17731_ok]
  decide +kernel
def t6319 : CertTree := (.advance 0 2 t17730)
theorem t6319_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,5,0,3] [] [] t6319 = true := by
  dsimp only [t6319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17730_ok]
  decide +kernel
end Pure11L72
