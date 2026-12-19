import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228171 : CertTree := (.conflictDup 4 7 7 9)
theorem t228171_ok : checkTreeNode 11 72 16 [4,6,0,1,11,2,7,15,5,3] [] [] t228171 = true := by
  decide +kernel
def t228170 : CertTree := (.conflictDup 1 3 3 7)
theorem t228170_ok : checkTreeNode 11 72 16 [4,6,15,1,11,2,7,0,5,3] [] [] t228170 = true := by
  decide +kernel
def t228169 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t228169_ok : checkTreeNode 11 72 16 [4,6,0,1,11,2,7,0,5,3] [15] [] t228169 = true := by
  decide +kernel
def t225164 : CertTree := (.branch false t228169 [(2,t228170),(7,t228171)])
theorem t225164_ok : checkTreeNode 11 72 15 [4,6,0,1,11,2,7,0,5,3] [] [] t225164 = true := by
  dsimp only [t225164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228169_ok,t228170_ok,t228171_ok]
  decide +kernel
def t218736 : CertTree := (.conflictDup 0 3 7 9)
theorem t218736_ok : checkTreeNode 11 72 14 [5,4,11,1,0,2,6,13,7,3] [] [] t218736 = true := by
  decide +kernel
def t218735 : CertTree := (.conflictDup 0 4 4 7)
theorem t218735_ok : checkTreeNode 11 72 14 [5,4,11,1,13,2,6,0,7,3] [] [] t218735 = true := by
  decide +kernel
def t218734 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218734_ok : checkTreeNode 11 72 14 [5,4,11,1,0,2,6,0,7,3] [13] [] t218734 = true := by
  decide +kernel
def t218733 : CertTree := (.advance 3 6 t225164)
theorem t218733_ok : checkTreeNode 11 72 14 [4,6,0,1,11,2,7,0,5,3] [] [] t218733 = true := by
  dsimp only [t218733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225164_ok]
  decide +kernel
def t218732 : CertTree := (.conflictDup 0 3 7 10)
theorem t218732_ok : checkTreeNode 11 72 14 [4,6,11,1,0,2,7,13,5,3] [] [] t218732 = true := by
  decide +kernel
def t218731 : CertTree := (.conflictDup 0 4 4 7)
theorem t218731_ok : checkTreeNode 11 72 14 [4,6,11,1,13,2,7,0,5,3] [] [] t218731 = true := by
  decide +kernel
def t218730 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218730_ok : checkTreeNode 11 72 14 [4,6,11,1,0,2,7,0,5,3] [13] [] t218730 = true := by
  decide +kernel
def t218729 : CertTree := (.conflictDup 0 3 7 9)
theorem t218729_ok : checkTreeNode 11 72 14 [4,5,11,1,0,2,6,13,7,3] [] [] t218729 = true := by
  decide +kernel
def t218728 : CertTree := (.conflictDup 0 4 4 7)
theorem t218728_ok : checkTreeNode 11 72 14 [4,5,11,1,13,2,6,0,7,3] [] [] t218728 = true := by
  decide +kernel
def t218727 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218727_ok : checkTreeNode 11 72 14 [4,5,11,1,0,2,6,0,7,3] [13] [] t218727 = true := by
  decide +kernel
def t204750 : CertTree := (.branch false t218734 [(4,t218735),(7,t218736)])
theorem t204750_ok : checkTreeNode 11 72 13 [5,4,11,1,0,2,6,0,7,3] [] [] t204750 = true := by
  dsimp only [t204750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218734_ok,t218735_ok,t218736_ok]
  decide +kernel
def t204749 : CertTree := (.advance 4 6 t218733)
theorem t204749_ok : checkTreeNode 11 72 13 [4,6,0,1,11,2,7,0,5,3] [] [] t204749 = true := by
  dsimp only [t204749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218733_ok]
  decide +kernel
def t204748 : CertTree := (.branch false t218730 [(4,t218731),(7,t218732)])
theorem t204748_ok : checkTreeNode 11 72 13 [4,6,11,1,0,2,7,0,5,3] [] [] t204748 = true := by
  dsimp only [t204748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218730_ok,t218731_ok,t218732_ok]
  decide +kernel
def t204747 : CertTree := (.branch false t218727 [(4,t218728),(7,t218729)])
theorem t204747_ok : checkTreeNode 11 72 13 [4,5,11,1,0,2,6,0,7,3] [] [] t204747 = true := by
  dsimp only [t204747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218727_ok,t218728_ok,t218729_ok]
  decide +kernel
def t179545 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t179545_ok : checkTreeNode 11 72 12 [5,4,0,1,0,2,6,11,7,3] [] [] t179545 = true := by
  decide +kernel
def t179544 : CertTree := (.dual 9997 [(141,p 0x15290714830a41452083c718838c2),(422,p 0x15290714830a41452083c718830c2),(141,p 0x15290714830841442083c718830c2)] [])
theorem t179544_ok : checkTreeNode 11 72 12 [5,4,0,1,11,2,6,0,7,3] [] [] t179544 = true := by
  decide +kernel
def t179543 : CertTree := (.advance 2 4 t204750)
theorem t179543_ok : checkTreeNode 11 72 12 [5,4,11,1,0,2,6,0,7,3] [] [] t179543 = true := by
  dsimp only [t179543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204750_ok]
  decide +kernel
def t179542 : CertTree := (.dual 10 [(1,p 0x2a520e25061e394824418820c2),(2,p 0x421018a50e18c4)] [])
theorem t179542_ok : checkTreeNode 11 72 12 [5,4,0,1,0,2,6,0,7,3] [11] [] t179542 = true := by
  decide +kernel
def t179541 : CertTree := (.conflictDup 0 3 7 10)
theorem t179541_ok : checkTreeNode 11 72 12 [4,9,6,1,0,2,10,11,5,3] [] [] t179541 = true := by
  decide +kernel
def t179540 : CertTree := (.conflictDup 3 5 5 7)
theorem t179540_ok : checkTreeNode 11 72 12 [4,9,6,1,11,2,10,0,5,3] [] [] t179540 = true := by
  decide +kernel
def t179539 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179539_ok : checkTreeNode 11 72 12 [4,9,6,1,0,2,10,0,5,3] [11] [] t179539 = true := by
  decide +kernel
def t179538 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t179538_ok : checkTreeNode 11 72 12 [4,6,0,1,0,2,7,11,5,3] [] [] t179538 = true := by
  decide +kernel
def t179537 : CertTree := (.advance 3 5 t204749)
theorem t179537_ok : checkTreeNode 11 72 12 [4,6,0,1,11,2,7,0,5,3] [] [] t179537 = true := by
  dsimp only [t179537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204749_ok]
  decide +kernel
def t179536 : CertTree := (.advance 2 4 t204748)
theorem t179536_ok : checkTreeNode 11 72 12 [4,6,11,1,0,2,7,0,5,3] [] [] t179536 = true := by
  dsimp only [t179536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204748_ok]
  decide +kernel
def t179535 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t179535_ok : checkTreeNode 11 72 12 [4,6,0,1,0,2,7,0,5,3] [11] [] t179535 = true := by
  decide +kernel
def t179534 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t179534_ok : checkTreeNode 11 72 12 [4,5,0,1,0,2,6,11,7,3] [] [] t179534 = true := by
  decide +kernel
def t179533 : CertTree := (.dual 9997 [(141,p 0x15290714830a41452083c718838c2),(422,p 0x15290714830a41452083c718830c2),(141,p 0x15290714830841442083c718830c2)] [])
theorem t179533_ok : checkTreeNode 11 72 12 [4,5,0,1,11,2,6,0,7,3] [] [] t179533 = true := by
  decide +kernel
def t179532 : CertTree := (.advance 2 4 t204747)
theorem t179532_ok : checkTreeNode 11 72 12 [4,5,11,1,0,2,6,0,7,3] [] [] t179532 = true := by
  dsimp only [t179532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204747_ok]
  decide +kernel
def t179531 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t179531_ok : checkTreeNode 11 72 12 [4,5,0,1,0,2,6,0,7,3] [11] [] t179531 = true := by
  decide +kernel
def t145733 : CertTree := (.branch false t179542 [(2,t179543),(4,t179544),(7,t179545)])
theorem t145733_ok : checkTreeNode 11 72 11 [5,4,0,1,0,2,6,0,7,3] [] [] t145733 = true := by
  dsimp only [t145733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179542_ok,t179543_ok,t179544_ok,t179545_ok]
  decide +kernel
def t145732 : CertTree := (.conflictDup 1 3 7 9)
theorem t145732_ok : checkTreeNode 11 72 11 [4,9,6,1,0,2,0,10,5,3] [] [] t145732 = true := by
  decide +kernel
def t145731 : CertTree := (.branch false t179539 [(4,t179540),(7,t179541)])
theorem t145731_ok : checkTreeNode 11 72 11 [4,9,6,1,0,2,10,0,5,3] [] [] t145731 = true := by
  dsimp only [t145731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179539_ok,t179540_ok,t179541_ok]
  decide +kernel
def t145730 : CertTree := (.conflictDup 0 2 3 6)
theorem t145730_ok : checkTreeNode 11 72 11 [4,9,6,1,10,2,0,0,5,3] [] [] t145730 = true := by
  decide +kernel
def t145729 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t145729_ok : checkTreeNode 11 72 11 [4,9,6,1,0,2,0,0,5,3] [10] [] t145729 = true := by
  decide +kernel
def t145728 : CertTree := (.branch false t179535 [(2,t179536),(4,t179537),(7,t179538)])
theorem t145728_ok : checkTreeNode 11 72 11 [4,6,0,1,0,2,7,0,5,3] [] [] t145728 = true := by
  dsimp only [t145728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179535_ok,t179536_ok,t179537_ok,t179538_ok]
  decide +kernel
def t145727 : CertTree := (.branch false t179531 [(2,t179532),(4,t179533),(7,t179534)])
theorem t145727_ok : checkTreeNode 11 72 11 [4,5,0,1,0,2,6,0,7,3] [] [] t145727 = true := by
  dsimp only [t145727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179531_ok,t179532_ok,t179533_ok,t179534_ok]
  decide +kernel
def t106657 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106657_ok : checkTreeNode 11 72 10 [6,4,0,1,0,2,9,7,5,3] [] [] t106657 = true := by
  decide +kernel
def t106656 : CertTree := (.conflictDup 3 6 7 9)
theorem t106656_ok : checkTreeNode 11 72 10 [6,4,0,1,9,2,0,7,5,3] [] [] t106656 = true := by
  decide +kernel
def t106655 : CertTree := (.conflictDup 0 2 2 4)
theorem t106655_ok : checkTreeNode 11 72 10 [6,4,9,1,0,2,0,7,5,3] [] [] t106655 = true := by
  decide +kernel
def t106654 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106654_ok : checkTreeNode 11 72 10 [6,4,0,1,0,2,0,7,5,3] [9] [] t106654 = true := by
  decide +kernel
def t106653 : CertTree := (.advance 8 10 t145733)
theorem t106653_ok : checkTreeNode 11 72 10 [5,4,0,1,0,2,6,0,7,3] [] [] t106653 = true := by
  dsimp only [t106653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145733_ok]
  decide +kernel
def t106652 : CertTree := (.dual 6 [(1,p 0x1324e61a314818a3122082)] [])
theorem t106652_ok : checkTreeNode 11 72 10 [4,0,6,1,0,2,0,9,5,3] [] [] t106652 = true := by
  decide +kernel
def t106651 : CertTree := (.dual 9999 [(222,p 0x2a520e29061e39481ca31a3082),(889,p 0x2a520e29061e394818a3122082)] [])
theorem t106651_ok : checkTreeNode 11 72 10 [4,0,6,1,0,2,9,0,5,3] [] [] t106651 = true := by
  decide +kernel
def t106650 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t106650_ok : checkTreeNode 11 72 10 [4,0,6,1,9,2,0,0,5,3] [] [] t106650 = true := by
  decide +kernel
def t106649 : CertTree := (.branch false t145729 [(4,t145730),(6,t145731),(7,t145732)])
theorem t106649_ok : checkTreeNode 11 72 10 [4,9,6,1,0,2,0,0,5,3] [] [] t106649 = true := by
  dsimp only [t106649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145729_ok,t145730_ok,t145731_ok,t145732_ok]
  decide +kernel
def t106648 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106648_ok : checkTreeNode 11 72 10 [4,0,6,1,0,2,0,0,5,3] [9] [] t106648 = true := by
  decide +kernel
def t106647 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106647_ok : checkTreeNode 11 72 10 [4,6,0,1,0,2,9,7,5,3] [] [] t106647 = true := by
  decide +kernel
def t106646 : CertTree := (.conflictDup 3 6 7 9)
theorem t106646_ok : checkTreeNode 11 72 10 [4,6,0,1,9,2,0,7,5,3] [] [] t106646 = true := by
  decide +kernel
def t106645 : CertTree := (.conflictDup 1 3 7 10)
theorem t106645_ok : checkTreeNode 11 72 10 [4,6,9,1,0,2,0,7,5,3] [] [] t106645 = true := by
  decide +kernel
def t106644 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106644_ok : checkTreeNode 11 72 10 [4,6,0,1,0,2,0,7,5,3] [9] [] t106644 = true := by
  decide +kernel
def t106643 : CertTree := (.advance 0 2 t145728)
theorem t106643_ok : checkTreeNode 11 72 10 [4,6,0,1,0,2,7,0,5,3] [] [] t106643 = true := by
  dsimp only [t106643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145728_ok]
  decide +kernel
def t106642 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106642_ok : checkTreeNode 11 72 10 [4,6,0,1,0,2,5,9,8,3] [] [] t106642 = true := by
  decide +kernel
def t106641 : CertTree := (.conflictDup 4 6 8 10)
theorem t106641_ok : checkTreeNode 11 72 10 [4,6,0,1,9,2,5,0,8,3] [] [] t106641 = true := by
  decide +kernel
def t106640 : CertTree := (.conflictDup 0 2 2 4)
theorem t106640_ok : checkTreeNode 11 72 10 [4,6,9,1,0,2,5,0,8,3] [] [] t106640 = true := by
  decide +kernel
def t106639 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106639_ok : checkTreeNode 11 72 10 [4,6,0,1,0,2,5,0,8,3] [9] [] t106639 = true := by
  decide +kernel
def t106638 : CertTree := (.advance 8 10 t145727)
theorem t106638_ok : checkTreeNode 11 72 10 [4,5,0,1,0,2,6,0,7,3] [] [] t106638 = true := by
  dsimp only [t106638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145727_ok]
  decide +kernel
def t67322 : CertTree := (.branch false t106654 [(2,t106655),(4,t106656),(6,t106657)])
theorem t67322_ok : checkTreeNode 11 72 9 [6,4,0,1,0,2,0,7,5,3] [] [] t67322 = true := by
  dsimp only [t67322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106654_ok,t106655_ok,t106656_ok,t106657_ok]
  decide +kernel
def t67321 : CertTree := (.conflictDup 5 7 8 10)
theorem t67321_ok : checkTreeNode 11 72 9 [5,4,0,1,0,2,8,6,7,3] [] [] t67321 = true := by
  decide +kernel
def t67320 : CertTree := (.conflictDup 4 6 8 10)
theorem t67320_ok : checkTreeNode 11 72 9 [5,4,0,1,8,2,0,6,7,3] [] [] t67320 = true := by
  decide +kernel
def t67319 : CertTree := (.conflictDup 1 4 7 9)
theorem t67319_ok : checkTreeNode 11 72 9 [5,4,8,1,0,2,0,6,7,3] [] [] t67319 = true := by
  decide +kernel
def t67318 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67318_ok : checkTreeNode 11 72 9 [5,4,0,1,0,2,0,6,7,3] [8] [] t67318 = true := by
  decide +kernel
def t67317 : CertTree := (.advance 0 2 t106653)
theorem t67317_ok : checkTreeNode 11 72 9 [5,4,0,1,0,2,6,0,7,3] [] [] t67317 = true := by
  dsimp only [t67317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106653_ok]
  decide +kernel
def t67316 : CertTree := (.branch false t106648 [(1,t106649),(4,t106650),(6,t106651),(7,t106652)])
theorem t67316_ok : checkTreeNode 11 72 9 [4,0,6,1,0,2,0,0,5,3] [] [] t67316 = true := by
  dsimp only [t67316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106648_ok,t106649_ok,t106650_ok,t106651_ok,t106652_ok]
  decide +kernel
def t67315 : CertTree := (.branch false t106644 [(2,t106645),(4,t106646),(6,t106647)])
theorem t67315_ok : checkTreeNode 11 72 9 [4,6,0,1,0,2,0,7,5,3] [] [] t67315 = true := by
  dsimp only [t67315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106644_ok,t106645_ok,t106646_ok,t106647_ok]
  decide +kernel
def t67314 : CertTree := (.advance 5 7 t106643)
theorem t67314_ok : checkTreeNode 11 72 9 [4,6,0,1,0,2,7,0,5,3] [] [] t67314 = true := by
  dsimp only [t67314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106643_ok]
  decide +kernel
def t67313 : CertTree := (.branch false t106639 [(2,t106640),(4,t106641),(7,t106642)])
theorem t67313_ok : checkTreeNode 11 72 9 [4,6,0,1,0,2,5,0,8,3] [] [] t67313 = true := by
  dsimp only [t67313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106639_ok,t106640_ok,t106641_ok,t106642_ok]
  decide +kernel
def t67312 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67312_ok : checkTreeNode 11 72 9 [4,6,0,1,0,2,5,8,0,3] [] [] t67312 = true := by
  decide +kernel
def t67311 : CertTree := (.conflictDup 0 2 4 6)
theorem t67311_ok : checkTreeNode 11 72 9 [4,6,0,1,8,2,5,0,0,3] [] [] t67311 = true := by
  decide +kernel
def t67310 : CertTree := (.dual 10001 [(159,p 0x555290714830f1ca40e51872883942),(952,p 0x1554a41c520c3c72903146),(1111,p 0x4a52)] [])
theorem t67310_ok : checkTreeNode 11 72 9 [4,6,8,1,0,2,5,0,0,3] [] [] t67310 = true := by
  decide +kernel
def t67309 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67309_ok : checkTreeNode 11 72 9 [4,6,0,1,0,2,5,0,0,3] [8] [] t67309 = true := by
  decide +kernel
def t67308 : CertTree := (.conflictDup 5 7 8 10)
theorem t67308_ok : checkTreeNode 11 72 9 [4,5,0,1,0,2,8,6,7,3] [] [] t67308 = true := by
  decide +kernel
def t67307 : CertTree := (.conflictDup 4 6 8 10)
theorem t67307_ok : checkTreeNode 11 72 9 [4,5,0,1,8,2,0,6,7,3] [] [] t67307 = true := by
  decide +kernel
def t67306 : CertTree := (.conflictDup 1 3 7 9)
theorem t67306_ok : checkTreeNode 11 72 9 [4,5,8,1,0,2,0,6,7,3] [] [] t67306 = true := by
  decide +kernel
def t67305 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67305_ok : checkTreeNode 11 72 9 [4,5,0,1,0,2,0,6,7,3] [8] [] t67305 = true := by
  decide +kernel
def t67304 : CertTree := (.advance 0 2 t106638)
theorem t67304_ok : checkTreeNode 11 72 9 [4,5,0,1,0,2,6,0,7,3] [] [] t67304 = true := by
  dsimp only [t67304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106638_ok]
  decide +kernel
def t35865 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t35865_ok : checkTreeNode 11 72 8 [0,4,0,1,0,2,7,6,5,3] [] [] t35865 = true := by
  decide +kernel
def t35864 : CertTree := (.conflictDup 3 5 8 10)
theorem t35864_ok : checkTreeNode 11 72 8 [0,4,0,1,7,2,0,6,5,3] [] [] t35864 = true := by
  decide +kernel
def t35863 : CertTree := (.conflictDup 2 4 8 10)
theorem t35863_ok : checkTreeNode 11 72 8 [0,4,7,1,0,2,0,6,5,3] [] [] t35863 = true := by
  decide +kernel
def t35862 : CertTree := (.conflictDup 0 2 7 9)
theorem t35862_ok : checkTreeNode 11 72 8 [7,4,0,1,0,2,0,6,5,3] [] [] t35862 = true := by
  decide +kernel
def t35861 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t35861_ok : checkTreeNode 11 72 8 [0,4,0,1,0,2,0,6,5,3] [7] [] t35861 = true := by
  decide +kernel
def t35860 : CertTree := (.advance 8 10 t67322)
theorem t35860_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,0,7,5,3] [] [] t35860 = true := by
  dsimp only [t35860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67322_ok]
  decide +kernel
def t35859 : CertTree := (.dual 10000 [(556,p 0x2a520e29061e394834618820c2),(555,p 0x2a520e29061e394834418820c2)] [])
theorem t35859_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,7,0,5,3] [] [] t35859 = true := by
  decide +kernel
def t35858 : CertTree := (.conflictDup 3 5 8 10)
theorem t35858_ok : checkTreeNode 11 72 8 [6,4,0,1,7,2,0,0,5,3] [] [] t35858 = true := by
  decide +kernel
def t35857 : CertTree := (.conflictDup 2 4 8 10)
theorem t35857_ok : checkTreeNode 11 72 8 [6,4,7,1,0,2,0,0,5,3] [] [] t35857 = true := by
  decide +kernel
def t35856 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35856_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,0,0,5,3] [7] [] t35856 = true := by
  decide +kernel
def t35855 : CertTree := (.conflictDup 0 2 8 10)
theorem t35855_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,0,5,7,3] [] [] t35855 = true := by
  decide +kernel
def t35854 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35854_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,7,5,0,3] [] [] t35854 = true := by
  decide +kernel
def t35853 : CertTree := (.conflictDup 0 2 3 6)
theorem t35853_ok : checkTreeNode 11 72 8 [6,4,0,1,7,2,0,5,0,3] [] [] t35853 = true := by
  decide +kernel
def t35852 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35852_ok : checkTreeNode 11 72 8 [6,4,7,1,0,2,0,5,0,3] [] [] t35852 = true := by
  decide +kernel
def t35851 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35851_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,0,5,0,3] [7] [] t35851 = true := by
  decide +kernel
def t35850 : CertTree := (.branch false t67318 [(2,t67319),(4,t67320),(6,t67321)])
theorem t35850_ok : checkTreeNode 11 72 8 [5,4,0,1,0,2,0,6,7,3] [] [] t35850 = true := by
  dsimp only [t35850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67318_ok,t67319_ok,t67320_ok,t67321_ok]
  decide +kernel
def t35849 : CertTree := (.conflictDup 0 2 5 7)
theorem t35849_ok : checkTreeNode 11 72 8 [5,4,0,1,0,2,7,6,0,3] [] [] t35849 = true := by
  decide +kernel
def t35848 : CertTree := (.conflictDup 0 2 4 6)
theorem t35848_ok : checkTreeNode 11 72 8 [5,4,0,1,7,2,0,6,0,3] [] [] t35848 = true := by
  decide +kernel
def t35847 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35847_ok : checkTreeNode 11 72 8 [5,4,7,1,0,2,0,6,0,3] [] [] t35847 = true := by
  decide +kernel
def t35846 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35846_ok : checkTreeNode 11 72 8 [5,4,0,1,0,2,0,6,0,3] [7] [] t35846 = true := by
  decide +kernel
def t35845 : CertTree := (.advance 5 7 t67317)
theorem t35845_ok : checkTreeNode 11 72 8 [5,4,0,1,0,2,6,0,7,3] [] [] t35845 = true := by
  dsimp only [t35845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67317_ok]
  decide +kernel
def t35844 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35844_ok : checkTreeNode 11 72 8 [5,4,0,1,0,2,6,7,0,3] [] [] t35844 = true := by
  decide +kernel
def t35843 : CertTree := (.conflictDup 3 5 5 7)
theorem t35843_ok : checkTreeNode 11 72 8 [5,4,0,1,7,2,6,0,0,3] [] [] t35843 = true := by
  decide +kernel
def t35842 : CertTree := (.conflictDup 2 4 5 7)
theorem t35842_ok : checkTreeNode 11 72 8 [5,4,7,1,0,2,6,0,0,3] [] [] t35842 = true := by
  decide +kernel
def t35841 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t35841_ok : checkTreeNode 11 72 8 [5,4,0,1,0,2,6,0,0,3] [7] [] t35841 = true := by
  decide +kernel
def t35840 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t35840_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,7,6,5,3] [] [] t35840 = true := by
  decide +kernel
def t35839 : CertTree := (.conflictDup 3 5 8 10)
theorem t35839_ok : checkTreeNode 11 72 8 [4,0,0,1,7,2,0,6,5,3] [] [] t35839 = true := by
  decide +kernel
def t35838 : CertTree := (.conflictDup 2 4 8 10)
theorem t35838_ok : checkTreeNode 11 72 8 [4,0,7,1,0,2,0,6,5,3] [] [] t35838 = true := by
  decide +kernel
def t35837 : CertTree := (.conflictDup 0 2 7 9)
theorem t35837_ok : checkTreeNode 11 72 8 [4,7,0,1,0,2,0,6,5,3] [] [] t35837 = true := by
  decide +kernel
def t35836 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35836_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,0,6,5,3] [7] [] t35836 = true := by
  decide +kernel
def t35835 : CertTree := (.advance 8 10 t67316)
theorem t35835_ok : checkTreeNode 11 72 8 [4,0,6,1,0,2,0,0,5,3] [] [] t35835 = true := by
  dsimp only [t35835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67316_ok]
  decide +kernel
def t35834 : CertTree := (.advance 8 10 t67315)
theorem t35834_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,7,5,3] [] [] t35834 = true := by
  dsimp only [t35834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67315_ok]
  decide +kernel
def t35833 : CertTree := (.advance 8 10 t67314)
theorem t35833_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,7,0,5,3] [] [] t35833 = true := by
  dsimp only [t35833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67314_ok]
  decide +kernel
def t35832 : CertTree := (.conflictDup 3 5 8 10)
theorem t35832_ok : checkTreeNode 11 72 8 [4,6,0,1,7,2,0,0,5,3] [] [] t35832 = true := by
  decide +kernel
def t35831 : CertTree := (.conflictDup 2 4 8 10)
theorem t35831_ok : checkTreeNode 11 72 8 [4,6,7,1,0,2,0,0,5,3] [] [] t35831 = true := by
  decide +kernel
def t35830 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35830_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,0,5,3] [7] [] t35830 = true := by
  decide +kernel
def t35829 : CertTree := (.conflictDup 5 7 8 10)
theorem t35829_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,7,5,6,3] [] [] t35829 = true := by
  decide +kernel
def t35828 : CertTree := (.conflictDup 4 6 8 10)
theorem t35828_ok : checkTreeNode 11 72 8 [4,0,0,1,7,2,0,5,6,3] [] [] t35828 = true := by
  decide +kernel
def t35827 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35827_ok : checkTreeNode 11 72 8 [4,0,7,1,0,2,0,5,6,3] [] [] t35827 = true := by
  decide +kernel
def t35826 : CertTree := (.conflictDup 0 2 7 9)
theorem t35826_ok : checkTreeNode 11 72 8 [4,7,0,1,0,2,0,5,6,3] [] [] t35826 = true := by
  decide +kernel
def t35825 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35825_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,0,5,6,3] [7] [] t35825 = true := by
  decide +kernel
def t35824 : CertTree := (.conflictDup 0 2 8 10)
theorem t35824_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,5,7,3] [] [] t35824 = true := by
  decide +kernel
def t35823 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35823_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,7,5,0,3] [] [] t35823 = true := by
  decide +kernel
def t35822 : CertTree := (.conflictDup 0 2 3 6)
theorem t35822_ok : checkTreeNode 11 72 8 [4,6,0,1,7,2,0,5,0,3] [] [] t35822 = true := by
  decide +kernel
def t35821 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35821_ok : checkTreeNode 11 72 8 [4,6,7,1,0,2,0,5,0,3] [] [] t35821 = true := by
  decide +kernel
def t35820 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35820_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,5,0,3] [7] [] t35820 = true := by
  decide +kernel
def t35819 : CertTree := (.branch false t67309 [(2,t67310),(4,t67311),(7,t67312),(8,t67313)])
theorem t35819_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,5,0,0,3] [] [] t35819 = true := by
  dsimp only [t35819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67309_ok,t67310_ok,t67311_ok,t67312_ok,t67313_ok]
  decide +kernel
def t35818 : CertTree := (.branch false t67305 [(2,t67306),(4,t67307),(6,t67308)])
theorem t35818_ok : checkTreeNode 11 72 8 [4,5,0,1,0,2,0,6,7,3] [] [] t35818 = true := by
  dsimp only [t35818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67305_ok,t67306_ok,t67307_ok,t67308_ok]
  decide +kernel
def t35817 : CertTree := (.conflictDup 0 2 5 7)
theorem t35817_ok : checkTreeNode 11 72 8 [4,5,0,1,0,2,7,6,0,3] [] [] t35817 = true := by
  decide +kernel
def t35816 : CertTree := (.conflictDup 0 2 4 6)
theorem t35816_ok : checkTreeNode 11 72 8 [4,5,0,1,7,2,0,6,0,3] [] [] t35816 = true := by
  decide +kernel
def t35815 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35815_ok : checkTreeNode 11 72 8 [4,5,7,1,0,2,0,6,0,3] [] [] t35815 = true := by
  decide +kernel
def t35814 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35814_ok : checkTreeNode 11 72 8 [4,5,0,1,0,2,0,6,0,3] [7] [] t35814 = true := by
  decide +kernel
def t35813 : CertTree := (.advance 5 7 t67304)
theorem t35813_ok : checkTreeNode 11 72 8 [4,5,0,1,0,2,6,0,7,3] [] [] t35813 = true := by
  dsimp only [t35813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67304_ok]
  decide +kernel
def t35812 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35812_ok : checkTreeNode 11 72 8 [4,5,0,1,0,2,6,7,0,3] [] [] t35812 = true := by
  decide +kernel
def t35811 : CertTree := (.conflictDup 3 5 5 7)
theorem t35811_ok : checkTreeNode 11 72 8 [4,5,0,1,7,2,6,0,0,3] [] [] t35811 = true := by
  decide +kernel
def t35810 : CertTree := (.conflictDup 2 4 5 7)
theorem t35810_ok : checkTreeNode 11 72 8 [4,5,7,1,0,2,6,0,0,3] [] [] t35810 = true := by
  decide +kernel
def t35809 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t35809_ok : checkTreeNode 11 72 8 [4,5,0,1,0,2,6,0,0,3] [7] [] t35809 = true := by
  decide +kernel
def t16357 : CertTree := (.branch false t35861 [(0,t35862),(2,t35863),(4,t35864),(6,t35865)])
theorem t16357_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,0,6,5,3] [] [] t16357 = true := by
  dsimp only [t16357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35861_ok,t35862_ok,t35863_ok,t35864_ok,t35865_ok]
  decide +kernel
def t16356 : CertTree := (.conflictDup 5 7 8 10)
theorem t16356_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,6,0,5,3] [] [] t16356 = true := by
  decide +kernel
def t16355 : CertTree := (.conflictDup 4 6 8 10)
theorem t16355_ok : checkTreeNode 11 72 7 [0,4,0,1,6,2,0,0,5,3] [] [] t16355 = true := by
  decide +kernel
def t16354 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16354_ok : checkTreeNode 11 72 7 [0,4,6,1,0,2,0,0,5,3] [] [] t16354 = true := by
  decide +kernel
def t16353 : CertTree := (.branch false t35856 [(2,t35857),(4,t35858),(6,t35859),(7,t35860)])
theorem t16353_ok : checkTreeNode 11 72 7 [6,4,0,1,0,2,0,0,5,3] [] [] t16353 = true := by
  dsimp only [t16353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35856_ok,t35857_ok,t35858_ok,t35859_ok,t35860_ok]
  decide +kernel
def t16352 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16352_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,0,0,5,3] [6] [] t16352 = true := by
  decide +kernel
def t16351 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16351_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,0,5,6,3] [] [] t16351 = true := by
  decide +kernel
def t16350 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t16350_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,6,5,0,3] [] [] t16350 = true := by
  decide +kernel
def t16349 : CertTree := (.dual 30 [(1,p 0xa94941528e610728739068a310b),(2,p 0x54a4a0a9073073945883109),(2,p 0x2a52503c73983863107),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t16349_ok : checkTreeNode 11 72 7 [0,4,0,1,6,2,0,5,0,3] [] [] t16349 = true := by
  decide +kernel
def t16348 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16348_ok : checkTreeNode 11 72 7 [0,4,6,1,0,2,0,5,0,3] [] [] t16348 = true := by
  decide +kernel
def t16347 : CertTree := (.branch false t35851 [(2,t35852),(4,t35853),(6,t35854),(8,t35855)])
theorem t16347_ok : checkTreeNode 11 72 7 [6,4,0,1,0,2,0,5,0,3] [] [] t16347 = true := by
  dsimp only [t16347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35851_ok,t35852_ok,t35853_ok,t35854_ok,t35855_ok]
  decide +kernel
def t16346 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16346_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,0,5,0,3] [6] [] t16346 = true := by
  decide +kernel
def t16345 : CertTree := (.conflictDup 0 2 8 10)
theorem t16345_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,0,0,6,3] [] [] t16345 = true := by
  decide +kernel
def t16344 : CertTree := (.branch false t35846 [(2,t35847),(4,t35848),(6,t35849),(8,t35850)])
theorem t16344_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,0,6,0,3] [] [] t16344 = true := by
  dsimp only [t16344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35846_ok,t35847_ok,t35848_ok,t35849_ok,t35850_ok]
  decide +kernel
def t16343 : CertTree := (.branch false t35841 [(2,t35842),(4,t35843),(7,t35844),(8,t35845)])
theorem t16343_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,6,0,0,3] [] [] t16343 = true := by
  dsimp only [t16343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35841_ok,t35842_ok,t35843_ok,t35844_ok,t35845_ok]
  decide +kernel
def t16342 : CertTree := (.conflictDup 0 2 3 6)
theorem t16342_ok : checkTreeNode 11 72 7 [5,4,0,1,6,2,0,0,0,3] [] [] t16342 = true := by
  decide +kernel
def t16341 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t16341_ok : checkTreeNode 11 72 7 [5,4,6,1,0,2,0,0,0,3] [] [] t16341 = true := by
  decide +kernel
def t16340 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16340_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,0,0,0,3] [6] [] t16340 = true := by
  decide +kernel
def t16339 : CertTree := (.branch false t35836 [(1,t35837),(2,t35838),(4,t35839),(6,t35840)])
theorem t16339_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,6,5,3] [] [] t16339 = true := by
  dsimp only [t16339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35836_ok,t35837_ok,t35838_ok,t35839_ok,t35840_ok]
  decide +kernel
def t16338 : CertTree := (.conflictDup 5 7 8 10)
theorem t16338_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,6,0,5,3] [] [] t16338 = true := by
  decide +kernel
def t16337 : CertTree := (.conflictDup 4 6 8 10)
theorem t16337_ok : checkTreeNode 11 72 7 [4,0,0,1,6,2,0,0,5,3] [] [] t16337 = true := by
  decide +kernel
def t16336 : CertTree := (.advance 2 4 t35835)
theorem t16336_ok : checkTreeNode 11 72 7 [4,0,6,1,0,2,0,0,5,3] [] [] t16336 = true := by
  dsimp only [t16336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35835_ok]
  decide +kernel
def t16335 : CertTree := (.branch false t35830 [(2,t35831),(4,t35832),(6,t35833),(7,t35834)])
theorem t16335_ok : checkTreeNode 11 72 7 [4,6,0,1,0,2,0,0,5,3] [] [] t16335 = true := by
  dsimp only [t16335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35830_ok,t35831_ok,t35832_ok,t35833_ok,t35834_ok]
  decide +kernel
def t16334 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16334_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,0,5,3] [6] [] t16334 = true := by
  decide +kernel
def t16333 : CertTree := (.branch false t35825 [(1,t35826),(2,t35827),(4,t35828),(6,t35829)])
theorem t16333_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,5,6,3] [] [] t16333 = true := by
  dsimp only [t16333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35825_ok,t35826_ok,t35827_ok,t35828_ok,t35829_ok]
  decide +kernel
def t16332 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16332_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,6,5,0,3] [] [] t16332 = true := by
  decide +kernel
def t16331 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16331_ok : checkTreeNode 11 72 7 [4,0,0,1,6,2,0,5,0,3] [] [] t16331 = true := by
  decide +kernel
def t16330 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16330_ok : checkTreeNode 11 72 7 [4,0,6,1,0,2,0,5,0,3] [] [] t16330 = true := by
  decide +kernel
def t16329 : CertTree := (.branch false t35820 [(2,t35821),(4,t35822),(6,t35823),(8,t35824)])
theorem t16329_ok : checkTreeNode 11 72 7 [4,6,0,1,0,2,0,5,0,3] [] [] t16329 = true := by
  dsimp only [t16329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35820_ok,t35821_ok,t35822_ok,t35823_ok,t35824_ok]
  decide +kernel
def t16328 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16328_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,5,0,3] [6] [] t16328 = true := by
  decide +kernel
def t16327 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16327_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,5,0,6,3] [] [] t16327 = true := by
  decide +kernel
def t16326 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16326_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,5,6,0,3] [] [] t16326 = true := by
  decide +kernel
def t16325 : CertTree := (.conflictDup 3 5 5 7)
theorem t16325_ok : checkTreeNode 11 72 7 [4,0,0,1,6,2,5,0,0,3] [] [] t16325 = true := by
  decide +kernel
def t16324 : CertTree := (.conflictDup 2 4 5 7)
theorem t16324_ok : checkTreeNode 11 72 7 [4,0,6,1,0,2,5,0,0,3] [] [] t16324 = true := by
  decide +kernel
def t16323 : CertTree := (.advance 5 7 t35819)
theorem t16323_ok : checkTreeNode 11 72 7 [4,6,0,1,0,2,5,0,0,3] [] [] t16323 = true := by
  dsimp only [t16323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35819_ok]
  decide +kernel
def t16322 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t16322_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,5,0,0,3] [6] [] t16322 = true := by
  decide +kernel
def t16321 : CertTree := (.conflictDup 0 2 8 10)
theorem t16321_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,0,0,6,3] [] [] t16321 = true := by
  decide +kernel
def t16320 : CertTree := (.branch false t35814 [(2,t35815),(4,t35816),(6,t35817),(8,t35818)])
theorem t16320_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,0,6,0,3] [] [] t16320 = true := by
  dsimp only [t16320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35814_ok,t35815_ok,t35816_ok,t35817_ok,t35818_ok]
  decide +kernel
def t16319 : CertTree := (.branch false t35809 [(2,t35810),(4,t35811),(7,t35812),(8,t35813)])
theorem t16319_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,6,0,0,3] [] [] t16319 = true := by
  dsimp only [t16319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35809_ok,t35810_ok,t35811_ok,t35812_ok,t35813_ok]
  decide +kernel
def t16318 : CertTree := (.conflictDup 0 2 3 6)
theorem t16318_ok : checkTreeNode 11 72 7 [4,5,0,1,6,2,0,0,0,3] [] [] t16318 = true := by
  decide +kernel
def t16317 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t16317_ok : checkTreeNode 11 72 7 [4,5,6,1,0,2,0,0,0,3] [] [] t16317 = true := by
  decide +kernel
def t16316 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16316_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,0,0,0,3] [6] [] t16316 = true := by
  decide +kernel
def t5684 : CertTree := (.branch false t16352 [(0,t16353),(2,t16354),(4,t16355),(6,t16356),(7,t16357)])
theorem t5684_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,0,0,5,3] [] [] t5684 = true := by
  dsimp only [t5684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16352_ok,t16353_ok,t16354_ok,t16355_ok,t16356_ok,t16357_ok]
  decide +kernel
def t5683 : CertTree := (.branch false t16346 [(0,t16347),(2,t16348),(4,t16349),(6,t16350),(8,t16351)])
theorem t5683_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,0,5,0,3] [] [] t5683 = true := by
  dsimp only [t5683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16346_ok,t16347_ok,t16348_ok,t16349_ok,t16350_ok,t16351_ok]
  decide +kernel
def t5682 : CertTree := (.dual 8 [(1,p 0x1554a41c4a0c3c729058a3109),(1,p 0x129485)] [])
theorem t5682_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,5,0,0,3] [] [] t5682 = true := by
  decide +kernel
def t5681 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t5681_ok : checkTreeNode 11 72 6 [0,4,0,1,5,2,0,0,0,3] [] [] t5681 = true := by
  decide +kernel
def t5680 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5680_ok : checkTreeNode 11 72 6 [0,4,5,1,0,2,0,0,0,3] [] [] t5680 = true := by
  decide +kernel
def t5679 : CertTree := (.branch false t16340 [(2,t16341),(4,t16342),(6,t16343),(7,t16344),(8,t16345)])
theorem t5679_ok : checkTreeNode 11 72 6 [5,4,0,1,0,2,0,0,0,3] [] [] t5679 = true := by
  dsimp only [t5679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16340_ok,t16341_ok,t16342_ok,t16343_ok,t16344_ok,t16345_ok]
  decide +kernel
def t5678 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5678_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,0,0,0,3] [5] [] t5678 = true := by
  decide +kernel
def t5677 : CertTree := (.branch false t16334 [(1,t16335),(2,t16336),(4,t16337),(6,t16338),(7,t16339)])
theorem t5677_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,0,5,3] [] [] t5677 = true := by
  dsimp only [t5677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16334_ok,t16335_ok,t16336_ok,t16337_ok,t16338_ok,t16339_ok]
  decide +kernel
def t5676 : CertTree := (.branch false t16328 [(1,t16329),(2,t16330),(4,t16331),(6,t16332),(8,t16333)])
theorem t5676_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,5,0,3] [] [] t5676 = true := by
  dsimp only [t5676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16328_ok,t16329_ok,t16330_ok,t16331_ok,t16332_ok,t16333_ok]
  decide +kernel
def t5675 : CertTree := (.branch false t16322 [(1,t16323),(2,t16324),(4,t16325),(7,t16326),(8,t16327)])
theorem t5675_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,5,0,0,3] [] [] t5675 = true := by
  dsimp only [t5675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16322_ok,t16323_ok,t16324_ok,t16325_ok,t16326_ok,t16327_ok]
  decide +kernel
def t5674 : CertTree := (.dual 16 [(1,p 0x1555528e614728839079a3082),(1,p 0x1544739c38a1082),(2,p 0x54842038a1082)] [])
theorem t5674_ok : checkTreeNode 11 72 6 [4,0,0,1,5,2,0,0,0,3] [] [] t5674 = true := by
  decide +kernel
def t5673 : CertTree := (.dual 10002 [(392,p 0x1555524e61e394818a3122082),(196,p 0x1555324e61e394818a3122082),(392,p 0x1555324e61a314818a3122082),(491,p 0x1555120e61a314818a3122082),(294,p 0x1544f1ce6121082),(1176,p 0x4a52)] [])
theorem t5673_ok : checkTreeNode 11 72 6 [4,0,5,1,0,2,0,0,0,3] [] [] t5673 = true := by
  decide +kernel
def t5672 : CertTree := (.branch false t16316 [(2,t16317),(4,t16318),(6,t16319),(7,t16320),(8,t16321)])
theorem t5672_ok : checkTreeNode 11 72 6 [4,5,0,1,0,2,0,0,0,3] [] [] t5672 = true := by
  dsimp only [t5672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16316_ok,t16317_ok,t16318_ok,t16319_ok,t16320_ok,t16321_ok]
  decide +kernel
def t5671 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t5671_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,0,0,3] [5] [] t5671 = true := by
  decide +kernel
def t1543 : CertTree := (.dual 10001 [(159,p 0x2aa94838a41878e520f3cf),(952,p 0x2aa94838a41878e520d249),(1111,p 0x4a52145),(2857,p 0x3)] [])
theorem t1543_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,4,0,0,3] [] [] t1543 = true := by
  decide +kernel
def t1542 : CertTree := (.dual 10005 [(556,p 0x2aaaa51cc28e50e720d34d),(555,p 0x1554f1ce60e72871c7),(556,p 0xaaa78e73071c7),(3333,p 0x3)] [])
theorem t1542_ok : checkTreeNode 11 72 5 [0,0,0,1,4,2,0,0,0,3] [] [] t1542 = true := by
  decide +kernel
def t1541 : CertTree := (.dual 9999 [(833,p 0x2aaaa49cc3c629031462c9),(417,p 0x2aaa641cc3462903146249),(208,p 0x2aaa239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1541_ok : checkTreeNode 11 72 5 [0,0,4,1,0,2,0,0,0,3] [] [] t1541 = true := by
  decide +kernel
def t1540 : CertTree := (.branch false t5678 [(0,t5679),(2,t5680),(4,t5681),(6,t5682),(7,t5683),(8,t5684)])
theorem t1540_ok : checkTreeNode 11 72 5 [0,4,0,1,0,2,0,0,0,3] [] [] t1540 = true := by
  dsimp only [t1540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5678_ok,t5679_ok,t5680_ok,t5681_ok,t5682_ok,t5683_ok,t5684_ok]
  decide +kernel
def t1539 : CertTree := (.branch false t5671 [(1,t5672),(2,t5673),(4,t5674),(6,t5675),(7,t5676),(8,t5677)])
theorem t1539_ok : checkTreeNode 11 72 5 [4,0,0,1,0,2,0,0,0,3] [] [] t1539 = true := by
  dsimp only [t1539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5671_ok,t5672_ok,t5673_ok,t5674_ok,t5675_ok,t5676_ok,t5677_ok]
  decide +kernel
end Pure11L72
