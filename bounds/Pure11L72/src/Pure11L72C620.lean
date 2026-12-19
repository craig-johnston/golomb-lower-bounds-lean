import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228466 : CertTree := (.conflictDup 1 3 6 9)
theorem t228466_ok : checkTreeNode 11 72 17 [1,2,16,10,7,8,4,9,5,6] [] [] t228466 = true := by
  decide +kernel
def t228465 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228465_ok : checkTreeNode 11 72 17 [1,2,0,10,7,8,4,9,5,6] [16] [] t228465 = true := by
  decide +kernel
def t225833 : CertTree := (.branch false t228465 [(2,t228466)])
theorem t225833_ok : checkTreeNode 11 72 16 [1,2,0,10,7,8,4,9,5,6] [] [] t225833 = true := by
  dsimp only [t225833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228465_ok,t228466_ok]
  decide +kernel
def t220349 : CertTree := (.advance 4 6 t225833)
theorem t220349_ok : checkTreeNode 11 72 15 [1,2,0,10,7,8,4,9,5,6] [] [] t220349 = true := by
  dsimp only [t220349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225833_ok]
  decide +kernel
def t207737 : CertTree := (.advance 7 9 t220349)
theorem t207737_ok : checkTreeNode 11 72 14 [1,2,0,10,7,8,4,9,5,6] [] [] t207737 = true := by
  dsimp only [t207737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220349_ok]
  decide +kernel
def t183576 : CertTree := (.conflictDup 0 5 7 10)
theorem t183576_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,4,12,10,5] [] [] t183576 = true := by
  decide +kernel
def t183575 : CertTree := (.conflictDup 1 4 4 6)
theorem t183575_ok : checkTreeNode 11 72 13 [1,2,6,11,7,12,4,0,10,5] [] [] t183575 = true := by
  decide +kernel
def t183574 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183574_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,4,0,10,5] [12] [] t183574 = true := by
  decide +kernel
def t183573 : CertTree := (.conflictDup 5 7 8 10)
theorem t183573_ok : checkTreeNode 11 72 13 [1,2,6,0,7,12,4,10,11,5] [] [] t183573 = true := by
  decide +kernel
def t183572 : CertTree := (.conflictDup 0 4 7 9)
theorem t183572_ok : checkTreeNode 11 72 13 [1,2,6,12,7,0,4,10,11,5] [] [] t183572 = true := by
  decide +kernel
def t183571 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183571_ok : checkTreeNode 11 72 13 [1,2,6,0,7,0,4,10,11,5] [12] [] t183571 = true := by
  decide +kernel
def t183570 : CertTree := (.conflictDup 4 7 7 9)
theorem t183570_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,4,10,12,5] [] [] t183570 = true := by
  decide +kernel
def t183569 : CertTree := (.conflictDup 2 5 5 8)
theorem t183569_ok : checkTreeNode 11 72 13 [1,2,6,12,7,11,4,10,0,5] [] [] t183569 = true := by
  decide +kernel
def t183568 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183568_ok : checkTreeNode 11 72 13 [1,2,6,0,7,11,4,10,0,5] [12] [] t183568 = true := by
  decide +kernel
def t183567 : CertTree := (.conflictDup 2 4 8 10)
theorem t183567_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,4,10,12,5] [] [] t183567 = true := by
  decide +kernel
def t183566 : CertTree := (.conflictDup 1 5 5 8)
theorem t183566_ok : checkTreeNode 11 72 13 [1,2,6,11,7,12,4,10,0,5] [] [] t183566 = true := by
  decide +kernel
def t183565 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t183565_ok : checkTreeNode 11 72 13 [1,2,6,11,7,0,4,10,0,5] [12] [] t183565 = true := by
  decide +kernel
def t183564 : CertTree := (.conflictDup 6 8 8 10)
theorem t183564_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,4,12,11,5] [] [] t183564 = true := by
  decide +kernel
def t183563 : CertTree := (.conflictDup 0 4 4 7)
theorem t183563_ok : checkTreeNode 11 72 13 [1,2,6,12,7,10,4,0,11,5] [] [] t183563 = true := by
  decide +kernel
def t183562 : CertTree := (.dual 1 [] [])
theorem t183562_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,4,0,11,5] [12] [] t183562 = true := by
  decide +kernel
def t183561 : CertTree := (.conflictDup 4 6 8 10)
theorem t183561_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,4,11,12,5] [] [] t183561 = true := by
  decide +kernel
def t183560 : CertTree := (.conflictDup 2 5 5 8)
theorem t183560_ok : checkTreeNode 11 72 13 [1,2,6,12,7,10,4,11,0,5] [] [] t183560 = true := by
  decide +kernel
def t183559 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183559_ok : checkTreeNode 11 72 13 [1,2,6,0,7,10,4,11,0,5] [12] [] t183559 = true := by
  decide +kernel
def t183558 : CertTree := (.advance 6 8 t207737)
theorem t183558_ok : checkTreeNode 11 72 13 [1,2,0,10,7,8,4,9,5,6] [] [] t183558 = true := by
  dsimp only [t183558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207737_ok]
  decide +kernel
def t151181 : CertTree := (.conflictDup 6 8 8 10)
theorem t151181_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,4,11,10,5] [] [] t151181 = true := by
  decide +kernel
def t151180 : CertTree := (.conflictDup 5 7 8 10)
theorem t151180_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,4,0,10,5] [] [] t151180 = true := by
  decide +kernel
def t151179 : CertTree := (.branch false t183574 [(5,t183575),(7,t183576)])
theorem t151179_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,4,0,10,5] [] [] t151179 = true := by
  dsimp only [t151179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183574_ok,t183575_ok,t183576_ok]
  decide +kernel
def t151178 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t151178_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,4,0,10,5] [11] [] t151178 = true := by
  decide +kernel
def t151177 : CertTree := (.branch false t183571 [(3,t183572),(5,t183573)])
theorem t151177_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,4,10,11,5] [] [] t151177 = true := by
  dsimp only [t151177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183571_ok,t183572_ok,t183573_ok]
  decide +kernel
def t151176 : CertTree := (.branch false t183568 [(3,t183569),(8,t183570)])
theorem t151176_ok : checkTreeNode 11 72 12 [1,2,6,0,7,11,4,10,0,5] [] [] t151176 = true := by
  dsimp only [t151176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183568_ok,t183569_ok,t183570_ok]
  decide +kernel
def t151175 : CertTree := (.branch false t183565 [(5,t183566),(8,t183567)])
theorem t151175_ok : checkTreeNode 11 72 12 [1,2,6,11,7,0,4,10,0,5] [] [] t151175 = true := by
  dsimp only [t151175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183565_ok,t183566_ok,t183567_ok]
  decide +kernel
def t151174 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t151174_ok : checkTreeNode 11 72 12 [1,2,6,0,7,0,4,10,0,5] [11] [] t151174 = true := by
  decide +kernel
def t151173 : CertTree := (.branch false t183562 [(3,t183563),(7,t183564)])
theorem t151173_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,4,0,11,5] [] [] t151173 = true := by
  dsimp only [t151173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183562_ok,t183563_ok,t183564_ok]
  decide +kernel
def t151172 : CertTree := (.branch false t183559 [(3,t183560),(8,t183561)])
theorem t151172_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,4,11,0,5] [] [] t151172 = true := by
  dsimp only [t151172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183559_ok,t183560_ok,t183561_ok]
  decide +kernel
def t151171 : CertTree := (.conflictDup 2 4 4 6)
theorem t151171_ok : checkTreeNode 11 72 12 [1,2,6,11,7,10,4,0,0,5] [] [] t151171 = true := by
  decide +kernel
def t151170 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t151170_ok : checkTreeNode 11 72 12 [1,2,6,0,7,10,4,0,0,5] [11] [] t151170 = true := by
  decide +kernel
def t151169 : CertTree := (.advance 5 7 t183558)
theorem t151169_ok : checkTreeNode 11 72 12 [1,2,0,10,7,8,4,9,5,6] [] [] t151169 = true := by
  dsimp only [t151169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183558_ok]
  decide +kernel
def t112659 : CertTree := (.conflictDup 3 5 5 7)
theorem t112659_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,4,9,7,5] [] [] t112659 = true := by
  decide +kernel
def t112658 : CertTree := (.conflictDup 1 3 8 10)
theorem t112658_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,4,9,7,5] [] [] t112658 = true := by
  decide +kernel
def t112657 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112657_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,4,9,7,5] [10] [] t112657 = true := by
  decide +kernel
def t112656 : CertTree := (.conflictDup 4 6 7 9)
theorem t112656_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,4,10,7,5] [] [] t112656 = true := by
  decide +kernel
def t112655 : CertTree := (.conflictDup 1 3 8 10)
theorem t112655_ok : checkTreeNode 11 72 11 [1,2,10,6,8,9,4,0,7,5] [] [] t112655 = true := by
  decide +kernel
def t112654 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112654_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,4,0,7,5] [10] [] t112654 = true := by
  decide +kernel
def t112653 : CertTree := (.conflictDup 3 5 7 9)
theorem t112653_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,4,7,9,5] [] [] t112653 = true := by
  decide +kernel
def t112652 : CertTree := (.conflictDup 2 4 7 9)
theorem t112652_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,4,7,9,5] [] [] t112652 = true := by
  decide +kernel
def t112651 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112651_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,4,7,9,5] [10] [] t112651 = true := by
  decide +kernel
def t112650 : CertTree := (.conflictDup 3 5 8 10)
theorem t112650_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,4,7,10,5] [] [] t112650 = true := by
  decide +kernel
def t112649 : CertTree := (.conflictDup 0 4 5 8)
theorem t112649_ok : checkTreeNode 11 72 11 [1,2,10,6,9,8,4,7,0,5] [] [] t112649 = true := by
  decide +kernel
def t112648 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112648_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,4,7,0,5] [10] [] t112648 = true := by
  decide +kernel
def t112647 : CertTree := (.conflictDup 4 6 7 9)
theorem t112647_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,4,7,10,5] [] [] t112647 = true := by
  decide +kernel
def t112646 : CertTree := (.conflictDup 0 3 5 7)
theorem t112646_ok : checkTreeNode 11 72 11 [1,2,10,6,8,9,4,7,0,5] [] [] t112646 = true := by
  decide +kernel
def t112645 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112645_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,4,7,0,5] [10] [] t112645 = true := by
  decide +kernel
def t112644 : CertTree := (.conflictDup 3 6 6 9)
theorem t112644_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,4,10,8,5] [] [] t112644 = true := by
  decide +kernel
def t112643 : CertTree := (.conflictDup 0 3 8 10)
theorem t112643_ok : checkTreeNode 11 72 11 [1,2,10,6,9,7,4,0,8,5] [] [] t112643 = true := by
  decide +kernel
def t112642 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112642_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,4,0,8,5] [10] [] t112642 = true := by
  decide +kernel
def t112641 : CertTree := (.conflictDup 4 6 7 9)
theorem t112641_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,4,8,9,5] [] [] t112641 = true := by
  decide +kernel
def t112640 : CertTree := (.conflictDup 1 3 6 8)
theorem t112640_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,4,8,9,5] [] [] t112640 = true := by
  decide +kernel
def t112639 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112639_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,4,8,9,5] [10] [] t112639 = true := by
  decide +kernel
def t112638 : CertTree := (.conflictDup 3 5 8 10)
theorem t112638_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,4,8,10,5] [] [] t112638 = true := by
  decide +kernel
def t112637 : CertTree := (.conflictDup 1 3 6 8)
theorem t112637_ok : checkTreeNode 11 72 11 [1,2,10,6,9,7,4,8,0,5] [] [] t112637 = true := by
  decide +kernel
def t112636 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112636_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,4,8,0,5] [10] [] t112636 = true := by
  decide +kernel
def t112635 : CertTree := (.conflictDup 4 6 8 10)
theorem t112635_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,4,9,10,5] [] [] t112635 = true := by
  decide +kernel
def t112634 : CertTree := (.conflictDup 0 3 6 8)
theorem t112634_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,4,9,0,5] [] [] t112634 = true := by
  decide +kernel
def t112633 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112633_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,4,9,0,5] [10] [] t112633 = true := by
  decide +kernel
def t112632 : CertTree := (.conflictDup 5 7 8 10)
theorem t112632_ok : checkTreeNode 11 72 11 [1,2,0,6,7,10,4,8,9,5] [] [] t112632 = true := by
  decide +kernel
def t112631 : CertTree := (.conflictDup 0 5 6 10)
theorem t112631_ok : checkTreeNode 11 72 11 [1,2,10,6,7,0,4,8,9,5] [] [] t112631 = true := by
  decide +kernel
def t112630 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112630_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,4,8,9,5] [10] [] t112630 = true := by
  decide +kernel
def t112629 : CertTree := (.conflictDup 6 8 8 10)
theorem t112629_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,4,10,9,5] [] [] t112629 = true := by
  decide +kernel
def t112628 : CertTree := (.conflictDup 1 3 5 7)
theorem t112628_ok : checkTreeNode 11 72 11 [1,2,10,6,7,8,4,0,9,5] [] [] t112628 = true := by
  decide +kernel
def t112627 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112627_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,4,0,9,5] [10] [] t112627 = true := by
  decide +kernel
def t112626 : CertTree := (.branch false t151178 [(3,t151179),(5,t151180),(7,t151181)])
theorem t112626_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,4,0,10,5] [] [] t112626 = true := by
  dsimp only [t112626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151178_ok,t151179_ok,t151180_ok,t151181_ok]
  decide +kernel
def t112625 : CertTree := (.branch false t151174 [(3,t151175),(5,t151176),(8,t151177)])
theorem t112625_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,4,10,0,5] [] [] t112625 = true := by
  dsimp only [t112625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151174_ok,t151175_ok,t151176_ok,t151177_ok]
  decide +kernel
def t112624 : CertTree := (.branch false t151170 [(3,t151171),(7,t151172),(8,t151173)])
theorem t112624_ok : checkTreeNode 11 72 11 [1,2,6,0,7,10,4,0,0,5] [] [] t112624 = true := by
  dsimp only [t112624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151170_ok,t151171_ok,t151172_ok,t151173_ok]
  decide +kernel
def t112623 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t112623_ok : checkTreeNode 11 72 11 [1,2,6,10,7,0,4,0,0,5] [] [] t112623 = true := by
  decide +kernel
def t112622 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t112622_ok : checkTreeNode 11 72 11 [1,2,6,0,7,0,4,0,0,5] [10] [] t112622 = true := by
  decide +kernel
def t112621 : CertTree := (.conflictDup 4 6 6 9)
theorem t112621_ok : checkTreeNode 11 72 11 [1,2,0,9,7,10,4,8,5,6] [] [] t112621 = true := by
  decide +kernel
def t112620 : CertTree := (.conflictDup 2 4 7 10)
theorem t112620_ok : checkTreeNode 11 72 11 [1,2,10,9,7,0,4,8,5,6] [] [] t112620 = true := by
  decide +kernel
def t112619 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112619_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,4,8,5,6] [10] [] t112619 = true := by
  decide +kernel
def t112618 : CertTree := (.advance 8 10 t151169)
theorem t112618_ok : checkTreeNode 11 72 11 [1,2,0,10,7,8,4,9,5,6] [] [] t112618 = true := by
  dsimp only [t112618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151169_ok]
  decide +kernel
def t112617 : CertTree := (.conflictDup 0 3 6 8)
theorem t112617_ok : checkTreeNode 11 72 11 [1,2,10,0,7,8,4,9,5,6] [] [] t112617 = true := by
  decide +kernel
def t112616 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t112616_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,4,9,5,6] [10] [] t112616 = true := by
  decide +kernel
def t112615 : CertTree := (.conflictDup 4 6 7 9)
theorem t112615_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,4,10,5,6] [] [] t112615 = true := by
  decide +kernel
def t112614 : CertTree := (.conflictDup 1 3 5 7)
theorem t112614_ok : checkTreeNode 11 72 11 [1,2,10,9,7,8,4,0,5,6] [] [] t112614 = true := by
  decide +kernel
def t112613 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112613_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,4,0,5,6] [10] [] t112613 = true := by
  decide +kernel
def t112612 : CertTree := (.conflictDup 5 7 7 9)
theorem t112612_ok : checkTreeNode 11 72 11 [1,2,0,8,7,10,4,9,5,6] [] [] t112612 = true := by
  decide +kernel
def t112611 : CertTree := (.conflictDup 1 4 7 10)
theorem t112611_ok : checkTreeNode 11 72 11 [1,2,10,8,7,0,4,9,5,6] [] [] t112611 = true := by
  decide +kernel
def t112610 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112610_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,4,9,5,6] [10] [] t112610 = true := by
  decide +kernel
def t112609 : CertTree := (.conflictDup 3 5 7 9)
theorem t112609_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,4,10,5,6] [] [] t112609 = true := by
  decide +kernel
def t112608 : CertTree := (.conflictDup 0 3 5 7)
theorem t112608_ok : checkTreeNode 11 72 11 [1,2,10,8,7,9,4,0,5,6] [] [] t112608 = true := by
  decide +kernel
def t112607 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112607_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,4,0,5,6] [10] [] t112607 = true := by
  decide +kernel
def t112606 : CertTree := (.conflictDup 4 6 7 10)
theorem t112606_ok : checkTreeNode 11 72 11 [1,2,0,7,9,10,4,8,5,6] [] [] t112606 = true := by
  decide +kernel
def t112605 : CertTree := (.conflictDup 1 4 7 10)
theorem t112605_ok : checkTreeNode 11 72 11 [1,2,10,7,9,0,4,8,5,6] [] [] t112605 = true := by
  decide +kernel
def t112604 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112604_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,4,8,5,6] [10] [] t112604 = true := by
  decide +kernel
def t112603 : CertTree := (.conflictDup 4 6 6 9)
theorem t112603_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,4,9,5,6] [] [] t112603 = true := by
  decide +kernel
def t112602 : CertTree := (.conflictDup 0 4 7 10)
theorem t112602_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,4,9,5,6] [] [] t112602 = true := by
  decide +kernel
def t112601 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112601_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,4,9,5,6] [10] [] t112601 = true := by
  decide +kernel
def t112600 : CertTree := (.conflictDup 4 7 7 10)
theorem t112600_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,4,10,5,6] [] [] t112600 = true := by
  decide +kernel
def t112599 : CertTree := (.conflictDup 1 3 5 7)
theorem t112599_ok : checkTreeNode 11 72 11 [1,2,10,7,9,8,4,0,5,6] [] [] t112599 = true := by
  decide +kernel
def t112598 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112598_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,4,0,5,6] [10] [] t112598 = true := by
  decide +kernel
def t112597 : CertTree := (.conflictDup 5 7 7 9)
theorem t112597_ok : checkTreeNode 11 72 11 [1,2,0,7,8,10,4,9,5,6] [] [] t112597 = true := by
  decide +kernel
def t112596 : CertTree := (.conflictDup 0 4 7 10)
theorem t112596_ok : checkTreeNode 11 72 11 [1,2,10,7,8,0,4,9,5,6] [] [] t112596 = true := by
  decide +kernel
def t112595 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112595_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,4,9,5,6] [10] [] t112595 = true := by
  decide +kernel
def t112594 : CertTree := (.conflictDup 4 7 7 10)
theorem t112594_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,4,10,5,6] [] [] t112594 = true := by
  decide +kernel
def t112593 : CertTree := (.conflictDup 0 3 5 7)
theorem t112593_ok : checkTreeNode 11 72 11 [1,2,10,7,8,9,4,0,5,6] [] [] t112593 = true := by
  decide +kernel
def t112592 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112592_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,4,0,5,6] [10] [] t112592 = true := by
  decide +kernel
def t73349 : CertTree := (.branch false t112657 [(2,t112658),(5,t112659)])
theorem t73349_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,9,7,5] [] [] t73349 = true := by
  dsimp only [t73349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112657_ok,t112658_ok,t112659_ok]
  decide +kernel
def t73348 : CertTree := (.branch false t112654 [(2,t112655),(7,t112656)])
theorem t73348_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,4,0,7,5] [] [] t73348 = true := by
  dsimp only [t73348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112654_ok,t112655_ok,t112656_ok]
  decide +kernel
def t73347 : CertTree := (.conflictDup 0 3 8 10)
theorem t73347_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,4,0,7,5] [] [] t73347 = true := by
  decide +kernel
def t73346 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t73346_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,0,7,5] [9] [] t73346 = true := by
  decide +kernel
def t73345 : CertTree := (.conflictDup 5 7 8 10)
theorem t73345_ok : checkTreeNode 11 72 10 [1,2,0,6,0,9,4,7,8,5] [] [] t73345 = true := by
  decide +kernel
def t73344 : CertTree := (.conflictDup 3 5 7 9)
theorem t73344_ok : checkTreeNode 11 72 10 [1,2,0,6,9,0,4,7,8,5] [] [] t73344 = true := by
  decide +kernel
def t73343 : CertTree := (.conflictDup 2 4 7 9)
theorem t73343_ok : checkTreeNode 11 72 10 [1,2,9,6,0,0,4,7,8,5] [] [] t73343 = true := by
  decide +kernel
def t73342 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73342_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,4,7,8,5] [9] [] t73342 = true := by
  decide +kernel
def t73341 : CertTree := (.branch false t112651 [(2,t112652),(4,t112653)])
theorem t73341_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,4,7,9,5] [] [] t73341 = true := by
  dsimp only [t73341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112651_ok,t112652_ok,t112653_ok]
  decide +kernel
def t73340 : CertTree := (.branch false t112648 [(2,t112649),(8,t112650)])
theorem t73340_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,4,7,0,5] [] [] t73340 = true := by
  dsimp only [t73340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112648_ok,t112649_ok,t112650_ok]
  decide +kernel
def t73339 : CertTree := (.conflictDup 1 3 6 8)
theorem t73339_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,4,7,0,5] [] [] t73339 = true := by
  decide +kernel
def t73338 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73338_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,4,7,0,5] [9] [] t73338 = true := by
  decide +kernel
def t73337 : CertTree := (.conflictDup 3 5 8 10)
theorem t73337_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,7,9,5] [] [] t73337 = true := by
  decide +kernel
def t73336 : CertTree := (.branch false t112645 [(2,t112646),(8,t112647)])
theorem t73336_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,4,7,0,5] [] [] t73336 = true := by
  dsimp only [t73336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112645_ok,t112646_ok,t112647_ok]
  decide +kernel
def t73335 : CertTree := (.conflictDup 1 3 6 8)
theorem t73335_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,4,7,0,5] [] [] t73335 = true := by
  decide +kernel
def t73334 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73334_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,7,0,5] [9] [] t73334 = true := by
  decide +kernel
def t73333 : CertTree := (.conflictDup 6 8 8 10)
theorem t73333_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,4,9,8,5] [] [] t73333 = true := by
  decide +kernel
def t73332 : CertTree := (.branch false t112642 [(2,t112643),(7,t112644)])
theorem t73332_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,4,0,8,5] [] [] t73332 = true := by
  dsimp only [t73332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112642_ok,t112643_ok,t112644_ok]
  decide +kernel
def t73331 : CertTree := (.conflictDup 1 3 5 7)
theorem t73331_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,4,0,8,5] [] [] t73331 = true := by
  decide +kernel
def t73330 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t73330_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,4,0,8,5] [9] [] t73330 = true := by
  decide +kernel
def t73329 : CertTree := (.branch false t112639 [(2,t112640),(4,t112641)])
theorem t73329_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,4,8,9,5] [] [] t73329 = true := by
  dsimp only [t73329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112639_ok,t112640_ok,t112641_ok]
  decide +kernel
def t73328 : CertTree := (.branch false t112636 [(2,t112637),(8,t112638)])
theorem t73328_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,4,8,0,5] [] [] t73328 = true := by
  dsimp only [t73328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112636_ok,t112637_ok,t112638_ok]
  decide +kernel
def t73327 : CertTree := (.conflictDup 0 3 6 8)
theorem t73327_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,4,8,0,5] [] [] t73327 = true := by
  decide +kernel
def t73326 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73326_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,4,8,0,5] [9] [] t73326 = true := by
  decide +kernel
def t73325 : CertTree := (.conflictDup 3 5 8 10)
theorem t73325_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,4,0,9,5] [] [] t73325 = true := by
  decide +kernel
def t73324 : CertTree := (.branch false t112633 [(2,t112634),(8,t112635)])
theorem t73324_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,4,9,0,5] [] [] t73324 = true := by
  dsimp only [t73324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112633_ok,t112634_ok,t112635_ok]
  decide +kernel
def t73323 : CertTree := (.conflictDup 1 3 5 7)
theorem t73323_ok : checkTreeNode 11 72 10 [1,2,9,6,8,7,4,0,0,5] [] [] t73323 = true := by
  decide +kernel
def t73322 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73322_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,4,0,0,5] [9] [] t73322 = true := by
  decide +kernel
def t73321 : CertTree := (.branch false t112630 [(2,t112631),(5,t112632)])
theorem t73321_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,4,8,9,5] [] [] t73321 = true := by
  dsimp only [t73321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112630_ok,t112631_ok,t112632_ok]
  decide +kernel
def t73320 : CertTree := (.conflictDup 3 5 5 7)
theorem t73320_ok : checkTreeNode 11 72 10 [1,2,0,6,7,9,4,8,0,5] [] [] t73320 = true := by
  decide +kernel
def t73319 : CertTree := (.conflictDup 0 3 6 8)
theorem t73319_ok : checkTreeNode 11 72 10 [1,2,9,6,7,0,4,8,0,5] [] [] t73319 = true := by
  decide +kernel
def t73318 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73318_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,4,8,0,5] [9] [] t73318 = true := by
  decide +kernel
def t73317 : CertTree := (.branch false t112627 [(2,t112628),(7,t112629)])
theorem t73317_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,4,0,9,5] [] [] t73317 = true := by
  dsimp only [t73317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112627_ok,t112628_ok,t112629_ok]
  decide +kernel
def t73316 : CertTree := (.conflictDup 3 5 6 8)
theorem t73316_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,4,9,0,5] [] [] t73316 = true := by
  decide +kernel
def t73315 : CertTree := (.conflictDup 0 3 5 7)
theorem t73315_ok : checkTreeNode 11 72 10 [1,2,9,6,7,8,4,0,0,5] [] [] t73315 = true := by
  decide +kernel
def t73314 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t73314_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,4,0,0,5] [9] [] t73314 = true := by
  decide +kernel
def t73313 : CertTree := (.branch false t112622 [(3,t112623),(5,t112624),(7,t112625),(8,t112626)])
theorem t73313_ok : checkTreeNode 11 72 10 [1,2,6,0,7,0,4,0,0,5] [] [] t73313 = true := by
  dsimp only [t73313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112622_ok,t112623_ok,t112624_ok,t112625_ok,t112626_ok]
  decide +kernel
def t73312 : CertTree := (.conflictDup 5 7 7 9)
theorem t73312_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,4,8,5,6] [] [] t73312 = true := by
  decide +kernel
def t73311 : CertTree := (.branch false t112619 [(2,t112620),(5,t112621)])
theorem t73311_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,4,8,5,6] [] [] t73311 = true := by
  dsimp only [t73311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112619_ok,t112620_ok,t112621_ok]
  decide +kernel
def t73310 : CertTree := (.conflictDup 1 3 8 10)
theorem t73310_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,4,8,5,6] [] [] t73310 = true := by
  decide +kernel
def t73309 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73309_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,4,8,5,6] [9] [] t73309 = true := by
  decide +kernel
def t73308 : CertTree := (.branch false t112616 [(2,t112617),(3,t112618)])
theorem t73308_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,4,9,5,6] [] [] t73308 = true := by
  dsimp only [t73308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112616_ok,t112617_ok,t112618_ok]
  decide +kernel
def t73307 : CertTree := (.branch false t112613 [(2,t112614),(7,t112615)])
theorem t73307_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,4,0,5,6] [] [] t73307 = true := by
  dsimp only [t73307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112613_ok,t112614_ok,t112615_ok]
  decide +kernel
def t73306 : CertTree := (.conflictDup 1 3 8 10)
theorem t73306_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,4,0,5,6] [] [] t73306 = true := by
  decide +kernel
def t73305 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t73305_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,4,0,5,6] [9] [] t73305 = true := by
  decide +kernel
def t73304 : CertTree := (.branch false t112610 [(2,t112611),(5,t112612)])
theorem t73304_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,4,9,5,6] [] [] t73304 = true := by
  dsimp only [t73304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112610_ok,t112611_ok,t112612_ok]
  decide +kernel
def t73303 : CertTree := (.branch false t112607 [(2,t112608),(7,t112609)])
theorem t73303_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,4,0,5,6] [] [] t73303 = true := by
  dsimp only [t73303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112607_ok,t112608_ok,t112609_ok]
  decide +kernel
def t73302 : CertTree := (.conflictDup 1 3 8 10)
theorem t73302_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,4,0,5,6] [] [] t73302 = true := by
  decide +kernel
def t73301 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t73301_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,4,0,5,6] [9] [] t73301 = true := by
  decide +kernel
def t73300 : CertTree := (.conflictDup 5 7 7 9)
theorem t73300_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,4,8,5,6] [] [] t73300 = true := by
  decide +kernel
def t73299 : CertTree := (.branch false t112604 [(2,t112605),(5,t112606)])
theorem t73299_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,4,8,5,6] [] [] t73299 = true := by
  dsimp only [t73299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112604_ok,t112605_ok,t112606_ok]
  decide +kernel
def t73298 : CertTree := (.conflictDup 1 3 8 10)
theorem t73298_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,4,8,5,6] [] [] t73298 = true := by
  decide +kernel
def t73297 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73297_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,4,8,5,6] [9] [] t73297 = true := by
  decide +kernel
def t73296 : CertTree := (.branch false t112601 [(2,t112602),(4,t112603)])
theorem t73296_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,4,9,5,6] [] [] t73296 = true := by
  dsimp only [t73296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112601_ok,t112602_ok,t112603_ok]
  decide +kernel
def t73295 : CertTree := (.branch false t112598 [(2,t112599),(7,t112600)])
theorem t73295_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,4,0,5,6] [] [] t73295 = true := by
  dsimp only [t73295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112598_ok,t112599_ok,t112600_ok]
  decide +kernel
def t73294 : CertTree := (.conflictDup 1 3 8 10)
theorem t73294_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,4,0,5,6] [] [] t73294 = true := by
  decide +kernel
def t73293 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t73293_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,4,0,5,6] [9] [] t73293 = true := by
  decide +kernel
def t73292 : CertTree := (.branch false t112595 [(2,t112596),(5,t112597)])
theorem t73292_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,4,9,5,6] [] [] t73292 = true := by
  dsimp only [t73292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112595_ok,t112596_ok,t112597_ok]
  decide +kernel
def t73291 : CertTree := (.branch false t112592 [(2,t112593),(7,t112594)])
theorem t73291_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,4,0,5,6] [] [] t73291 = true := by
  dsimp only [t73291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112592_ok,t112593_ok,t112594_ok]
  decide +kernel
def t73290 : CertTree := (.conflictDup 1 3 8 10)
theorem t73290_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,4,0,5,6] [] [] t73290 = true := by
  decide +kernel
def t73289 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t73289_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,4,0,5,6] [9] [] t73289 = true := by
  decide +kernel
def t40989 : CertTree := (.conflictDup 6 8 8 10)
theorem t40989_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,8,7,5] [] [] t40989 = true := by
  decide +kernel
def t40988 : CertTree := (.conflictDup 5 7 8 10)
theorem t40988_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,4,0,7,5] [] [] t40988 = true := by
  decide +kernel
def t40987 : CertTree := (.branch false t73346 [(2,t73347),(5,t73348),(7,t73349)])
theorem t40987_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,4,0,7,5] [] [] t40987 = true := by
  dsimp only [t40987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73346_ok,t73347_ok,t73348_ok,t73349_ok]
  decide +kernel
def t40986 : CertTree := (.dual 3 [(1,p 0x4c841c79a2948)] [])
theorem t40986_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,4,0,7,5] [] [] t40986 = true := by
  decide +kernel
def t40985 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t40985_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,0,7,5] [8] [] t40985 = true := by
  decide +kernel
def t40984 : CertTree := (.branch false t73342 [(2,t73343),(4,t73344),(5,t73345)])
theorem t40984_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,7,8,5] [] [] t40984 = true := by
  dsimp only [t40984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73342_ok,t73343_ok,t73344_ok,t73345_ok]
  decide +kernel
def t40983 : CertTree := (.branch false t73338 [(2,t73339),(4,t73340),(8,t73341)])
theorem t40983_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,4,7,0,5] [] [] t40983 = true := by
  dsimp only [t40983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73338_ok,t73339_ok,t73340_ok,t73341_ok]
  decide +kernel
def t40982 : CertTree := (.branch false t73334 [(2,t73335),(5,t73336),(8,t73337)])
theorem t40982_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,4,7,0,5] [] [] t40982 = true := by
  dsimp only [t40982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73334_ok,t73335_ok,t73336_ok,t73337_ok]
  decide +kernel
def t40981 : CertTree := (.conflictDup 0 3 6 8)
theorem t40981_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,4,7,0,5] [] [] t40981 = true := by
  decide +kernel
def t40980 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t40980_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,7,0,5] [8] [] t40980 = true := by
  decide +kernel
def t40979 : CertTree := (.branch false t73330 [(2,t73331),(4,t73332),(7,t73333)])
theorem t40979_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,4,0,8,5] [] [] t40979 = true := by
  dsimp only [t40979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73330_ok,t73331_ok,t73332_ok,t73333_ok]
  decide +kernel
def t40978 : CertTree := (.branch false t73326 [(2,t73327),(4,t73328),(8,t73329)])
theorem t40978_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,4,8,0,5] [] [] t40978 = true := by
  dsimp only [t40978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73326_ok,t73327_ok,t73328_ok,t73329_ok]
  decide +kernel
def t40977 : CertTree := (.branch false t73322 [(2,t73323),(7,t73324),(8,t73325)])
theorem t40977_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,4,0,0,5] [] [] t40977 = true := by
  dsimp only [t40977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73322_ok,t73323_ok,t73324_ok,t73325_ok]
  decide +kernel
def t40976 : CertTree := (.conflictDup 0 3 5 7)
theorem t40976_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,4,0,0,5] [] [] t40976 = true := by
  decide +kernel
def t40975 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t40975_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,4,0,0,5] [8] [] t40975 = true := by
  decide +kernel
def t40974 : CertTree := (.conflictDup 3 5 8 10)
theorem t40974_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,4,0,8,5] [] [] t40974 = true := by
  decide +kernel
def t40973 : CertTree := (.branch false t73318 [(2,t73319),(5,t73320),(8,t73321)])
theorem t40973_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,4,8,0,5] [] [] t40973 = true := by
  dsimp only [t40973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73318_ok,t73319_ok,t73320_ok,t73321_ok]
  decide +kernel
def t40972 : CertTree := (.branch false t73314 [(2,t73315),(7,t73316),(8,t73317)])
theorem t40972_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,4,0,0,5] [] [] t40972 = true := by
  dsimp only [t40972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73314_ok,t73315_ok,t73316_ok,t73317_ok]
  decide +kernel
def t40971 : CertTree := (.dual 8 [(1,p 0xaaa520e4473143188),(1,p 0x1521081a318a)] [])
theorem t40971_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,4,0,0,5] [] [] t40971 = true := by
  decide +kernel
def t40970 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t40970_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,4,0,0,5] [8] [] t40970 = true := by
  decide +kernel
def t40969 : CertTree := (.advance 0 3 t73313)
theorem t40969_ok : checkTreeNode 11 72 9 [1,2,6,0,7,0,4,0,0,5] [] [] t40969 = true := by
  dsimp only [t40969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73313_ok]
  decide +kernel
def t40968 : CertTree := (.branch false t73309 [(2,t73310),(3,t73311),(5,t73312)])
theorem t40968_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,8,5,6] [] [] t40968 = true := by
  dsimp only [t40968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73309_ok,t73310_ok,t73311_ok,t73312_ok]
  decide +kernel
def t40967 : CertTree := (.branch false t73305 [(2,t73306),(3,t73307),(7,t73308)])
theorem t40967_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,4,0,5,6] [] [] t40967 = true := by
  dsimp only [t40967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73305_ok,t73306_ok,t73307_ok,t73308_ok]
  decide +kernel
def t40966 : CertTree := (.branch false t73301 [(2,t73302),(5,t73303),(7,t73304)])
theorem t40966_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,4,0,5,6] [] [] t40966 = true := by
  dsimp only [t40966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73301_ok,t73302_ok,t73303_ok,t73304_ok]
  decide +kernel
def t40965 : CertTree := (.conflictDup 0 3 8 10)
theorem t40965_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,4,0,5,6] [] [] t40965 = true := by
  decide +kernel
def t40964 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t40964_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,0,5,6] [8] [] t40964 = true := by
  decide +kernel
def t40963 : CertTree := (.branch false t73297 [(2,t73298),(4,t73299),(5,t73300)])
theorem t40963_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,8,5,6] [] [] t40963 = true := by
  dsimp only [t40963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73297_ok,t73298_ok,t73299_ok,t73300_ok]
  decide +kernel
def t40962 : CertTree := (.branch false t73293 [(2,t73294),(4,t73295),(7,t73296)])
theorem t40962_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,4,0,5,6] [] [] t40962 = true := by
  dsimp only [t40962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73293_ok,t73294_ok,t73295_ok,t73296_ok]
  decide +kernel
def t40961 : CertTree := (.branch false t73289 [(2,t73290),(5,t73291),(7,t73292)])
theorem t40961_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,4,0,5,6] [] [] t40961 = true := by
  dsimp only [t40961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73289_ok,t73290_ok,t73291_ok,t73292_ok]
  decide +kernel
def t40960 : CertTree := (.conflictDup 0 3 8 10)
theorem t40960_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,4,0,5,6] [] [] t40960 = true := by
  decide +kernel
def t40959 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t40959_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,0,5,6] [8] [] t40959 = true := by
  decide +kernel
def t19667 : CertTree := (.branch false t40985 [(2,t40986),(4,t40987),(5,t40988),(7,t40989)])
theorem t19667_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,0,7,5] [] [] t19667 = true := by
  dsimp only [t19667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40985_ok,t40986_ok,t40987_ok,t40988_ok,t40989_ok]
  decide +kernel
def t19666 : CertTree := (.branch false t40980 [(2,t40981),(4,t40982),(5,t40983),(8,t40984)])
theorem t19666_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,7,0,5] [] [] t19666 = true := by
  dsimp only [t19666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40980_ok,t40981_ok,t40982_ok,t40983_ok,t40984_ok]
  decide +kernel
def t19665 : CertTree := (.branch false t40975 [(2,t40976),(4,t40977),(7,t40978),(8,t40979)])
theorem t19665_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,4,0,0,5] [] [] t19665 = true := by
  dsimp only [t19665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40975_ok,t40976_ok,t40977_ok,t40978_ok,t40979_ok]
  decide +kernel
def t19664 : CertTree := (.branch false t40970 [(2,t40971),(5,t40972),(7,t40973),(8,t40974)])
theorem t19664_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,4,0,0,5] [] [] t19664 = true := by
  dsimp only [t19664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40970_ok,t40971_ok,t40972_ok,t40973_ok,t40974_ok]
  decide +kernel
def t19663 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t19663_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,4,0,0,5] [] [] t19663 = true := by
  decide +kernel
def t19662 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t19662_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,0,0,5] [7] [] t19662 = true := by
  decide +kernel
def t19661 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t19661_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,4,0,7,5] [] [] t19661 = true := by
  decide +kernel
def t19660 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t19660_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,4,7,0,5] [] [] t19660 = true := by
  decide +kernel
def t19659 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t19659_ok : checkTreeNode 11 72 8 [1,2,6,0,0,7,4,0,0,5] [] [] t19659 = true := by
  decide +kernel
def t19658 : CertTree := (.advance 1 3 t40969)
theorem t19658_ok : checkTreeNode 11 72 8 [1,2,6,0,7,0,4,0,0,5] [] [] t19658 = true := by
  dsimp only [t19658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40969_ok]
  decide +kernel
def t19657 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t19657_ok : checkTreeNode 11 72 8 [1,2,6,7,0,0,4,0,0,5] [] [] t19657 = true := by
  decide +kernel
def t19656 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t19656_ok : checkTreeNode 11 72 8 [1,2,6,0,0,0,4,0,0,5] [7] [] t19656 = true := by
  decide +kernel
def t19655 : CertTree := (.conflictDup 6 8 8 10)
theorem t19655_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,7,5,6] [] [] t19655 = true := by
  decide +kernel
def t19654 : CertTree := (.conflictDup 5 7 8 10)
theorem t19654_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,4,0,5,6] [] [] t19654 = true := by
  decide +kernel
def t19653 : CertTree := (.branch false t40964 [(2,t40965),(3,t40966),(5,t40967),(7,t40968)])
theorem t19653_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,4,0,5,6] [] [] t19653 = true := by
  dsimp only [t19653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40964_ok,t40965_ok,t40966_ok,t40967_ok,t40968_ok]
  decide +kernel
def t19652 : CertTree := (.branch false t40959 [(2,t40960),(4,t40961),(5,t40962),(7,t40963)])
theorem t19652_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,4,0,5,6] [] [] t19652 = true := by
  dsimp only [t19652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40959_ok,t40960_ok,t40961_ok,t40962_ok,t40963_ok]
  decide +kernel
def t19651 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t19651_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,4,0,5,6] [] [] t19651 = true := by
  decide +kernel
def t19650 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t19650_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,0,5,6] [7] [] t19650 = true := by
  decide +kernel
def t7082 : CertTree := (.branch false t19662 [(2,t19663),(4,t19664),(5,t19665),(7,t19666),(8,t19667)])
theorem t7082_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,4,0,0,5] [] [] t7082 = true := by
  dsimp only [t7082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19662_ok,t19663_ok,t19664_ok,t19665_ok,t19666_ok,t19667_ok]
  decide +kernel
def t7081 : CertTree := (.branch false t19656 [(3,t19657),(4,t19658),(5,t19659),(7,t19660),(8,t19661)])
theorem t7081_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,4,0,0,5] [] [] t7081 = true := by
  dsimp only [t7081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19656_ok,t19657_ok,t19658_ok,t19659_ok,t19660_ok,t19661_ok]
  decide +kernel
def t7080 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t7080_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,0,0,5] [6] [] t7080 = true := by
  decide +kernel
def t7079 : CertTree := (.branch false t19650 [(2,t19651),(3,t19652),(4,t19653),(5,t19654),(7,t19655)])
theorem t7079_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,0,5,6] [] [] t7079 = true := by
  dsimp only [t7079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19650_ok,t19651_ok,t19652_ok,t19653_ok,t19654_ok,t19655_ok]
  decide +kernel
end Pure11L72
