import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220397 : CertTree := (.conflictDup 1 4 7 9)
theorem t220397_ok : checkTreeNode 11 72 15 [1,2,9,7,0,5,8,14,4,6] [] [] t220397 = true := by
  decide +kernel
def t220396 : CertTree := (.conflictDup 0 4 4 6)
theorem t220396_ok : checkTreeNode 11 72 15 [1,2,9,7,14,5,8,0,4,6] [] [] t220396 = true := by
  decide +kernel
def t220395 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t220395_ok : checkTreeNode 11 72 15 [1,2,9,7,0,5,8,0,4,6] [14] [] t220395 = true := by
  decide +kernel
def t220394 : CertTree := (.conflictDup 0 3 6 8)
theorem t220394_ok : checkTreeNode 11 72 15 [1,2,14,8,7,5,11,6,4,9] [] [] t220394 = true := by
  decide +kernel
def t220393 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220393_ok : checkTreeNode 11 72 15 [1,2,0,8,7,5,11,6,4,9] [14] [] t220393 = true := by
  decide +kernel
def t207832 : CertTree := (.branch false t220395 [(4,t220396),(7,t220397)])
theorem t207832_ok : checkTreeNode 11 72 14 [1,2,9,7,0,5,8,0,4,6] [] [] t207832 = true := by
  dsimp only [t207832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220395_ok,t220396_ok,t220397_ok]
  decide +kernel
def t207831 : CertTree := (.branch false t220393 [(2,t220394)])
theorem t207831_ok : checkTreeNode 11 72 14 [1,2,0,8,7,5,11,6,4,9] [] [] t207831 = true := by
  dsimp only [t207831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220393_ok,t220394_ok]
  decide +kernel
def t183793 : CertTree := (.conflictDup 4 6 7 10)
theorem t183793_ok : checkTreeNode 11 72 13 [1,2,0,9,12,5,8,7,4,6] [] [] t183793 = true := by
  decide +kernel
def t183792 : CertTree := (.conflictDup 0 3 6 8)
theorem t183792_ok : checkTreeNode 11 72 13 [1,2,12,9,0,5,8,7,4,6] [] [] t183792 = true := by
  decide +kernel
def t183791 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183791_ok : checkTreeNode 11 72 13 [1,2,0,9,0,5,8,7,4,6] [12] [] t183791 = true := by
  decide +kernel
def t183790 : CertTree := (.conflictDup 3 5 6 9)
theorem t183790_ok : checkTreeNode 11 72 13 [1,2,0,12,8,5,9,7,4,6] [] [] t183790 = true := by
  decide +kernel
def t183789 : CertTree := (.conflictDup 1 3 5 7)
theorem t183789_ok : checkTreeNode 11 72 13 [1,2,12,0,8,5,9,7,4,6] [] [] t183789 = true := by
  decide +kernel
def t183788 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183788_ok : checkTreeNode 11 72 13 [1,2,0,0,8,5,9,7,4,6] [12] [] t183788 = true := by
  decide +kernel
def t183787 : CertTree := (.conflictDup 4 6 7 10)
theorem t183787_ok : checkTreeNode 11 72 13 [1,2,0,8,12,5,9,7,4,6] [] [] t183787 = true := by
  decide +kernel
def t183786 : CertTree := (.conflictDup 2 4 6 9)
theorem t183786_ok : checkTreeNode 11 72 13 [1,2,12,8,0,5,9,7,4,6] [] [] t183786 = true := by
  decide +kernel
def t183785 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183785_ok : checkTreeNode 11 72 13 [1,2,0,8,0,5,9,7,4,6] [12] [] t183785 = true := by
  decide +kernel
def t183784 : CertTree := (.advance 5 7 t207832)
theorem t183784_ok : checkTreeNode 11 72 13 [1,2,9,7,0,5,8,0,4,6] [] [] t183784 = true := by
  dsimp only [t183784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207832_ok]
  decide +kernel
def t183783 : CertTree := (.conflictDup 4 6 7 10)
theorem t183783_ok : checkTreeNode 11 72 13 [1,2,0,9,12,5,8,6,4,7] [] [] t183783 = true := by
  decide +kernel
def t183782 : CertTree := (.conflictDup 1 3 6 8)
theorem t183782_ok : checkTreeNode 11 72 13 [1,2,12,9,0,5,8,6,4,7] [] [] t183782 = true := by
  decide +kernel
def t183781 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183781_ok : checkTreeNode 11 72 13 [1,2,0,9,0,5,8,6,4,7] [12] [] t183781 = true := by
  decide +kernel
def t183780 : CertTree := (.conflictDup 4 6 7 10)
theorem t183780_ok : checkTreeNode 11 72 13 [1,2,0,8,12,5,9,6,4,7] [] [] t183780 = true := by
  decide +kernel
def t183779 : CertTree := (.conflictDup 0 3 6 8)
theorem t183779_ok : checkTreeNode 11 72 13 [1,2,12,8,0,5,9,6,4,7] [] [] t183779 = true := by
  decide +kernel
def t183778 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183778_ok : checkTreeNode 11 72 13 [1,2,0,8,0,5,9,6,4,7] [12] [] t183778 = true := by
  decide +kernel
def t183777 : CertTree := (.advance 8 10 t207831)
theorem t183777_ok : checkTreeNode 11 72 13 [1,2,0,8,7,5,11,6,4,9] [] [] t183777 = true := by
  dsimp only [t183777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207831_ok]
  decide +kernel
def t151591 : CertTree := (.branch false t183791 [(2,t183792),(4,t183793)])
theorem t151591_ok : checkTreeNode 11 72 12 [1,2,0,9,0,5,8,7,4,6] [] [] t151591 = true := by
  dsimp only [t151591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183791_ok,t183792_ok,t183793_ok]
  decide +kernel
def t151590 : CertTree := (.branch false t183788 [(2,t183789),(3,t183790)])
theorem t151590_ok : checkTreeNode 11 72 12 [1,2,0,0,8,5,9,7,4,6] [] [] t151590 = true := by
  dsimp only [t151590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183788_ok,t183789_ok,t183790_ok]
  decide +kernel
def t151589 : CertTree := (.branch false t183785 [(2,t183786),(4,t183787)])
theorem t151589_ok : checkTreeNode 11 72 12 [1,2,0,8,0,5,9,7,4,6] [] [] t151589 = true := by
  dsimp only [t151589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183785_ok,t183786_ok,t183787_ok]
  decide +kernel
def t151588 : CertTree := (.conflictDup 3 6 6 9)
theorem t151588_ok : checkTreeNode 11 72 12 [1,2,0,9,8,5,7,11,4,6] [] [] t151588 = true := by
  decide +kernel
def t151587 : CertTree := (.conflictDup 2 4 4 7)
theorem t151587_ok : checkTreeNode 11 72 12 [1,2,11,9,8,5,7,0,4,6] [] [] t151587 = true := by
  decide +kernel
def t151586 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151586_ok : checkTreeNode 11 72 12 [1,2,0,9,8,5,7,0,4,6] [11] [] t151586 = true := by
  decide +kernel
def t151585 : CertTree := (.conflictDup 3 5 7 10)
theorem t151585_ok : checkTreeNode 11 72 12 [1,2,0,8,11,5,7,9,4,6] [] [] t151585 = true := by
  decide +kernel
def t151584 : CertTree := (.conflictDup 2 4 7 10)
theorem t151584_ok : checkTreeNode 11 72 12 [1,2,11,8,0,5,7,9,4,6] [] [] t151584 = true := by
  decide +kernel
def t151583 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151583_ok : checkTreeNode 11 72 12 [1,2,0,8,0,5,7,9,4,6] [11] [] t151583 = true := by
  decide +kernel
def t151582 : CertTree := (.conflictDup 4 7 7 10)
theorem t151582_ok : checkTreeNode 11 72 12 [1,2,0,8,9,5,7,11,4,6] [] [] t151582 = true := by
  decide +kernel
def t151581 : CertTree := (.conflictDup 1 4 4 7)
theorem t151581_ok : checkTreeNode 11 72 12 [1,2,11,8,9,5,7,0,4,6] [] [] t151581 = true := by
  decide +kernel
def t151580 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151580_ok : checkTreeNode 11 72 12 [1,2,0,8,9,5,7,0,4,6] [11] [] t151580 = true := by
  decide +kernel
def t151579 : CertTree := (.conflictDup 3 6 7 10)
theorem t151579_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,8,11,4,6] [] [] t151579 = true := by
  decide +kernel
def t151578 : CertTree := (.conflictDup 1 3 5 7)
theorem t151578_ok : checkTreeNode 11 72 12 [1,2,11,9,7,5,8,0,4,6] [] [] t151578 = true := by
  decide +kernel
def t151577 : CertTree := (.dual 9997 [(833,p 0xa94838a4184a0a34618830c2),(834,p 0x4210)] [])
theorem t151577_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,8,0,4,6] [11] [] t151577 = true := by
  decide +kernel
def t151576 : CertTree := (.conflictDup 3 6 6 8)
theorem t151576_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,11,9,4,6] [] [] t151576 = true := by
  decide +kernel
def t151575 : CertTree := (.conflictDup 2 4 7 10)
theorem t151575_ok : checkTreeNode 11 72 12 [1,2,11,8,7,5,0,9,4,6] [] [] t151575 = true := by
  decide +kernel
def t151574 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t151574_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,0,9,4,6] [11] [] t151574 = true := by
  decide +kernel
def t151573 : CertTree := (.conflictDup 4 7 7 10)
theorem t151573_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,9,11,4,6] [] [] t151573 = true := by
  decide +kernel
def t151572 : CertTree := (.conflictDup 0 3 5 7)
theorem t151572_ok : checkTreeNode 11 72 12 [1,2,11,8,7,5,9,0,4,6] [] [] t151572 = true := by
  decide +kernel
def t151571 : CertTree := (.dual 9997 [(833,p 0xa94838a4184a0a34618830c2),(834,p 0x4210)] [])
theorem t151571_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,9,0,4,6] [11] [] t151571 = true := by
  decide +kernel
def t151570 : CertTree := (.conflictDup 3 5 7 10)
theorem t151570_ok : checkTreeNode 11 72 12 [1,2,0,7,11,5,9,8,4,6] [] [] t151570 = true := by
  decide +kernel
def t151569 : CertTree := (.conflictDup 2 4 7 10)
theorem t151569_ok : checkTreeNode 11 72 12 [1,2,11,7,0,5,9,8,4,6] [] [] t151569 = true := by
  decide +kernel
def t151568 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151568_ok : checkTreeNode 11 72 12 [1,2,0,7,0,5,9,8,4,6] [11] [] t151568 = true := by
  decide +kernel
def t151567 : CertTree := (.conflictDup 3 5 5 7)
theorem t151567_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,11,8,4,6] [] [] t151567 = true := by
  decide +kernel
def t151566 : CertTree := (.conflictDup 2 4 7 10)
theorem t151566_ok : checkTreeNode 11 72 12 [1,2,11,7,9,5,0,8,4,6] [] [] t151566 = true := by
  decide +kernel
def t151565 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t151565_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,0,8,4,6] [11] [] t151565 = true := by
  decide +kernel
def t151564 : CertTree := (.conflictDup 3 6 7 10)
theorem t151564_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,8,11,4,6] [] [] t151564 = true := by
  decide +kernel
def t151563 : CertTree := (.conflictDup 1 3 5 7)
theorem t151563_ok : checkTreeNode 11 72 12 [1,2,11,7,9,5,8,0,4,6] [] [] t151563 = true := by
  decide +kernel
def t151562 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151562_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,8,0,4,6] [11] [] t151562 = true := by
  decide +kernel
def t151561 : CertTree := (.advance 0 3 t183784)
theorem t151561_ok : checkTreeNode 11 72 12 [1,2,9,7,0,5,8,0,4,6] [] [] t151561 = true := by
  dsimp only [t151561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183784_ok]
  decide +kernel
def t151560 : CertTree := (.conflictDup 3 5 7 9)
theorem t151560_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,9,11,4,6] [] [] t151560 = true := by
  decide +kernel
def t151559 : CertTree := (.conflictDup 0 3 5 7)
theorem t151559_ok : checkTreeNode 11 72 12 [1,2,11,7,8,5,9,0,4,6] [] [] t151559 = true := by
  decide +kernel
def t151558 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151558_ok : checkTreeNode 11 72 12 [1,2,0,7,8,5,9,0,4,6] [11] [] t151558 = true := by
  decide +kernel
def t151557 : CertTree := (.branch false t183781 [(2,t183782),(4,t183783)])
theorem t151557_ok : checkTreeNode 11 72 12 [1,2,0,9,0,5,8,6,4,7] [] [] t151557 = true := by
  dsimp only [t151557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183781_ok,t183782_ok,t183783_ok]
  decide +kernel
def t151556 : CertTree := (.branch false t183778 [(2,t183779),(4,t183780)])
theorem t151556_ok : checkTreeNode 11 72 12 [1,2,0,8,0,5,9,6,4,7] [] [] t151556 = true := by
  dsimp only [t151556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183778_ok,t183779_ok,t183780_ok]
  decide +kernel
def t151555 : CertTree := (.advance 4 6 t183777)
theorem t151555_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,11,6,4,9] [] [] t151555 = true := by
  dsimp only [t151555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183777_ok]
  decide +kernel
def t151554 : CertTree := (.conflictDup 1 3 8 10)
theorem t151554_ok : checkTreeNode 11 72 12 [1,2,11,8,7,5,0,6,4,9] [] [] t151554 = true := by
  decide +kernel
def t151553 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151553_ok : checkTreeNode 11 72 12 [1,2,0,8,7,5,0,6,4,9] [11] [] t151553 = true := by
  decide +kernel
def t151552 : CertTree := (.conflictDup 3 5 7 10)
theorem t151552_ok : checkTreeNode 11 72 12 [1,2,0,7,11,5,9,6,4,8] [] [] t151552 = true := by
  decide +kernel
def t151551 : CertTree := (.conflictDup 2 4 7 10)
theorem t151551_ok : checkTreeNode 11 72 12 [1,2,11,7,0,5,9,6,4,8] [] [] t151551 = true := by
  decide +kernel
def t151550 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151550_ok : checkTreeNode 11 72 12 [1,2,0,7,0,5,9,6,4,8] [11] [] t151550 = true := by
  decide +kernel
def t151549 : CertTree := (.conflictDup 3 6 6 9)
theorem t151549_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,11,6,4,8] [] [] t151549 = true := by
  decide +kernel
def t151548 : CertTree := (.conflictDup 2 4 7 10)
theorem t151548_ok : checkTreeNode 11 72 12 [1,2,11,7,9,5,0,6,4,8] [] [] t151548 = true := by
  decide +kernel
def t151547 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151547_ok : checkTreeNode 11 72 12 [1,2,0,7,9,5,0,6,4,8] [11] [] t151547 = true := by
  decide +kernel
def t113275 : CertTree := (.advance 7 9 t151591)
theorem t113275_ok : checkTreeNode 11 72 11 [1,2,0,9,0,5,8,7,4,6] [] [] t113275 = true := by
  dsimp only [t113275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151591_ok]
  decide +kernel
def t113274 : CertTree := (.advance 7 9 t151590)
theorem t113274_ok : checkTreeNode 11 72 11 [1,2,0,0,8,5,9,7,4,6] [] [] t113274 = true := by
  dsimp only [t113274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151590_ok]
  decide +kernel
def t113273 : CertTree := (.advance 7 9 t151589)
theorem t113273_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,9,7,4,6] [] [] t113273 = true := by
  dsimp only [t113273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151589_ok]
  decide +kernel
def t113272 : CertTree := (.branch false t151586 [(2,t151587),(7,t151588)])
theorem t113272_ok : checkTreeNode 11 72 11 [1,2,0,9,8,5,7,0,4,6] [] [] t113272 = true := by
  dsimp only [t113272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151586_ok,t151587_ok,t151588_ok]
  decide +kernel
def t113271 : CertTree := (.branch false t151583 [(2,t151584),(4,t151585)])
theorem t113271_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,7,9,4,6] [] [] t113271 = true := by
  dsimp only [t113271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151583_ok,t151584_ok,t151585_ok]
  decide +kernel
def t113270 : CertTree := (.branch false t151580 [(2,t151581),(7,t151582)])
theorem t113270_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,7,0,4,6] [] [] t113270 = true := by
  dsimp only [t113270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151580_ok,t151581_ok,t151582_ok]
  decide +kernel
def t113269 : CertTree := (.branch false t151577 [(2,t151578),(7,t151579)])
theorem t113269_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,8,0,4,6] [] [] t113269 = true := by
  dsimp only [t113269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151577_ok,t151578_ok,t151579_ok]
  decide +kernel
def t113268 : CertTree := (.branch false t151574 [(2,t151575),(6,t151576)])
theorem t113268_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,0,9,4,6] [] [] t113268 = true := by
  dsimp only [t113268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151574_ok,t151575_ok,t151576_ok]
  decide +kernel
def t113267 : CertTree := (.branch false t151571 [(2,t151572),(7,t151573)])
theorem t113267_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,9,0,4,6] [] [] t113267 = true := by
  dsimp only [t113267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151571_ok,t151572_ok,t151573_ok]
  decide +kernel
def t113266 : CertTree := (.branch false t151568 [(2,t151569),(4,t151570)])
theorem t113266_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,9,8,4,6] [] [] t113266 = true := by
  dsimp only [t113266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151568_ok,t151569_ok,t151570_ok]
  decide +kernel
def t113265 : CertTree := (.branch false t151565 [(2,t151566),(6,t151567)])
theorem t113265_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,0,8,4,6] [] [] t113265 = true := by
  dsimp only [t113265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151565_ok,t151566_ok,t151567_ok]
  decide +kernel
def t113264 : CertTree := (.branch false t151562 [(2,t151563),(7,t151564)])
theorem t113264_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,8,0,4,6] [] [] t113264 = true := by
  dsimp only [t113264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151562_ok,t151563_ok,t151564_ok]
  decide +kernel
def t113263 : CertTree := (.advance 1 3 t151561)
theorem t113263_ok : checkTreeNode 11 72 11 [1,2,9,7,0,5,8,0,4,6] [] [] t113263 = true := by
  dsimp only [t113263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151561_ok]
  decide +kernel
def t113262 : CertTree := (.branch false t151558 [(2,t151559),(7,t151560)])
theorem t113262_ok : checkTreeNode 11 72 11 [1,2,0,7,8,5,9,0,4,6] [] [] t113262 = true := by
  dsimp only [t113262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151558_ok,t151559_ok,t151560_ok]
  decide +kernel
def t113261 : CertTree := (.advance 8 10 t151557)
theorem t113261_ok : checkTreeNode 11 72 11 [1,2,0,9,0,5,8,6,4,7] [] [] t113261 = true := by
  dsimp only [t113261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151557_ok]
  decide +kernel
def t113260 : CertTree := (.advance 8 10 t151556)
theorem t113260_ok : checkTreeNode 11 72 11 [1,2,0,8,0,5,9,6,4,7] [] [] t113260 = true := by
  dsimp only [t113260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151556_ok]
  decide +kernel
def t113259 : CertTree := (.branch false t151553 [(2,t151554),(6,t151555)])
theorem t113259_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,0,6,4,9] [] [] t113259 = true := by
  dsimp only [t113259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151553_ok,t151554_ok,t151555_ok]
  decide +kernel
def t113258 : CertTree := (.branch false t151550 [(2,t151551),(4,t151552)])
theorem t113258_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,9,6,4,8] [] [] t113258 = true := by
  dsimp only [t113258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151550_ok,t151551_ok,t151552_ok]
  decide +kernel
def t113257 : CertTree := (.branch false t151547 [(2,t151548),(6,t151549)])
theorem t113257_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,0,6,4,8] [] [] t113257 = true := by
  dsimp only [t113257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151547_ok,t151548_ok,t151549_ok]
  decide +kernel
def t113256 : CertTree := (.conflictDup 3 6 6 9)
theorem t113256_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,6,10,4,9] [] [] t113256 = true := by
  decide +kernel
def t113255 : CertTree := (.conflictDup 0 3 8 10)
theorem t113255_ok : checkTreeNode 11 72 11 [1,2,10,8,7,5,6,0,4,9] [] [] t113255 = true := by
  decide +kernel
def t113254 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113254_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,6,0,4,9] [10] [] t113254 = true := by
  decide +kernel
def t113253 : CertTree := (.conflictDup 4 7 7 10)
theorem t113253_ok : checkTreeNode 11 72 11 [1,2,0,7,10,5,6,9,4,8] [] [] t113253 = true := by
  decide +kernel
def t113252 : CertTree := (.conflictDup 1 3 8 10)
theorem t113252_ok : checkTreeNode 11 72 11 [1,2,10,7,0,5,6,9,4,8] [] [] t113252 = true := by
  decide +kernel
def t113251 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113251_ok : checkTreeNode 11 72 11 [1,2,0,7,0,5,6,9,4,8] [10] [] t113251 = true := by
  decide +kernel
def t113250 : CertTree := (.conflictDup 4 6 7 9)
theorem t113250_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,6,10,4,8] [] [] t113250 = true := by
  decide +kernel
def t113249 : CertTree := (.conflictDup 1 3 8 10)
theorem t113249_ok : checkTreeNode 11 72 11 [1,2,10,7,9,5,6,0,4,8] [] [] t113249 = true := by
  decide +kernel
def t113248 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113248_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,6,0,4,8] [10] [] t113248 = true := by
  decide +kernel
def t113247 : CertTree := (.conflictDup 3 5 7 9)
theorem t113247_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,7,10,4,9] [] [] t113247 = true := by
  decide +kernel
def t113246 : CertTree := (.conflictDup 0 3 8 10)
theorem t113246_ok : checkTreeNode 11 72 11 [1,2,10,8,6,5,7,0,4,9] [] [] t113246 = true := by
  decide +kernel
def t113245 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113245_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,7,0,4,9] [10] [] t113245 = true := by
  decide +kernel
def t113244 : CertTree := (.conflictDup 5 7 7 9)
theorem t113244_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,9,10,4,8] [] [] t113244 = true := by
  decide +kernel
def t113243 : CertTree := (.conflictDup 1 3 8 10)
theorem t113243_ok : checkTreeNode 11 72 11 [1,2,10,7,6,5,9,0,4,8] [] [] t113243 = true := by
  decide +kernel
def t113242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113242_ok : checkTreeNode 11 72 11 [1,2,0,7,6,5,9,0,4,8] [10] [] t113242 = true := by
  decide +kernel
def t113241 : CertTree := (.conflictDup 3 6 6 9)
theorem t113241_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,9,8,4,7] [] [] t113241 = true := by
  decide +kernel
def t113240 : CertTree := (.conflictDup 0 4 7 10)
theorem t113240_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,9,8,4,7] [] [] t113240 = true := by
  decide +kernel
def t113239 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113239_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,9,8,4,7] [10] [] t113239 = true := by
  decide +kernel
def t113238 : CertTree := (.conflictDup 3 5 5 7)
theorem t113238_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,10,8,4,7] [] [] t113238 = true := by
  decide +kernel
def t113237 : CertTree := (.conflictDup 0 4 7 10)
theorem t113237_ok : checkTreeNode 11 72 11 [1,2,10,6,9,5,0,8,4,7] [] [] t113237 = true := by
  decide +kernel
def t113236 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t113236_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,0,8,4,7] [10] [] t113236 = true := by
  decide +kernel
def t113235 : CertTree := (.conflictDup 4 6 7 9)
theorem t113235_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,8,10,4,7] [] [] t113235 = true := by
  decide +kernel
def t113234 : CertTree := (.conflictDup 0 3 5 7)
theorem t113234_ok : checkTreeNode 11 72 11 [1,2,10,6,9,5,8,0,4,7] [] [] t113234 = true := by
  decide +kernel
def t113233 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113233_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,8,0,4,7] [10] [] t113233 = true := by
  decide +kernel
def t113232 : CertTree := (.conflictDup 3 5 6 8)
theorem t113232_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,9,7,4,8] [] [] t113232 = true := by
  decide +kernel
def t113231 : CertTree := (.conflictDup 1 3 8 10)
theorem t113231_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,9,7,4,8] [] [] t113231 = true := by
  decide +kernel
def t113230 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113230_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,9,7,4,8] [10] [] t113230 = true := by
  decide +kernel
def t113229 : CertTree := (.conflictDup 3 5 5 7)
theorem t113229_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,10,7,4,8] [] [] t113229 = true := by
  decide +kernel
def t113228 : CertTree := (.conflictDup 1 3 8 10)
theorem t113228_ok : checkTreeNode 11 72 11 [1,2,10,6,9,5,0,7,4,8] [] [] t113228 = true := by
  decide +kernel
def t113227 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t113227_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,0,7,4,8] [10] [] t113227 = true := by
  decide +kernel
def t74411 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t74411_ok : checkTreeNode 11 72 10 [1,2,0,0,9,5,8,7,4,6] [] [] t74411 = true := by
  decide +kernel
def t74410 : CertTree := (.advance 8 10 t113275)
theorem t74410_ok : checkTreeNode 11 72 10 [1,2,0,9,0,5,8,7,4,6] [] [] t74410 = true := by
  dsimp only [t74410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113275_ok]
  decide +kernel
def t74409 : CertTree := (.conflictDup 1 3 7 9)
theorem t74409_ok : checkTreeNode 11 72 10 [1,2,9,0,0,5,8,7,4,6] [] [] t74409 = true := by
  decide +kernel
def t74408 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74408_ok : checkTreeNode 11 72 10 [1,2,0,0,0,5,8,7,4,6] [9] [] t74408 = true := by
  decide +kernel
def t74407 : CertTree := (.advance 8 10 t113274)
theorem t74407_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,9,7,4,6] [] [] t74407 = true := by
  dsimp only [t74407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113274_ok]
  decide +kernel
def t74406 : CertTree := (.conflictDup 3 5 7 10)
theorem t74406_ok : checkTreeNode 11 72 10 [1,2,0,9,8,5,0,7,4,6] [] [] t74406 = true := by
  decide +kernel
def t74405 : CertTree := (.conflictDup 1 3 7 9)
theorem t74405_ok : checkTreeNode 11 72 10 [1,2,9,0,8,5,0,7,4,6] [] [] t74405 = true := by
  decide +kernel
def t74404 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t74404_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,0,7,4,6] [9] [] t74404 = true := by
  decide +kernel
def t74403 : CertTree := (.advance 8 10 t113273)
theorem t74403_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,9,7,4,6] [] [] t74403 = true := by
  dsimp only [t74403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113273_ok]
  decide +kernel
def t74402 : CertTree := (.conflictDup 3 5 7 10)
theorem t74402_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,0,7,4,6] [] [] t74402 = true := by
  decide +kernel
def t74401 : CertTree := (.conflictDup 2 4 7 10)
theorem t74401_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,0,7,4,6] [] [] t74401 = true := by
  decide +kernel
def t74400 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74400_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,0,7,4,6] [9] [] t74400 = true := by
  decide +kernel
def t74399 : CertTree := (.conflictDup 4 6 7 9)
theorem t74399_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,7,9,4,6] [] [] t74399 = true := by
  decide +kernel
def t74398 : CertTree := (.advance 8 10 t113272)
theorem t74398_ok : checkTreeNode 11 72 10 [1,2,0,9,8,5,7,0,4,6] [] [] t74398 = true := by
  dsimp only [t74398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113272_ok]
  decide +kernel
def t74397 : CertTree := (.conflictDup 0 3 5 7)
theorem t74397_ok : checkTreeNode 11 72 10 [1,2,9,0,8,5,7,0,4,6] [] [] t74397 = true := by
  decide +kernel
def t74396 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t74396_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,7,0,4,6] [9] [] t74396 = true := by
  decide +kernel
def t74395 : CertTree := (.advance 8 10 t113271)
theorem t74395_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,9,4,6] [] [] t74395 = true := by
  dsimp only [t74395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113271_ok]
  decide +kernel
def t74394 : CertTree := (.advance 8 10 t113270)
theorem t74394_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,7,0,4,6] [] [] t74394 = true := by
  dsimp only [t74394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113270_ok]
  decide +kernel
def t74393 : CertTree := (.conflictDup 0 3 5 7)
theorem t74393_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,7,0,4,6] [] [] t74393 = true := by
  decide +kernel
def t74392 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t74392_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,0,4,6] [9] [] t74392 = true := by
  decide +kernel
def t74391 : CertTree := (.conflictDup 5 7 7 9)
theorem t74391_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,8,9,4,6] [] [] t74391 = true := by
  decide +kernel
def t74390 : CertTree := (.advance 8 10 t113269)
theorem t74390_ok : checkTreeNode 11 72 10 [1,2,0,9,7,5,8,0,4,6] [] [] t74390 = true := by
  dsimp only [t74390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113269_ok]
  decide +kernel
def t74389 : CertTree := (.conflictDup 0 3 4 6)
theorem t74389_ok : checkTreeNode 11 72 10 [1,2,9,0,7,5,8,0,4,6] [] [] t74389 = true := by
  decide +kernel
def t74388 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t74388_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,8,0,4,6] [9] [] t74388 = true := by
  decide +kernel
def t74387 : CertTree := (.advance 8 10 t113268)
theorem t74387_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,9,4,6] [] [] t74387 = true := by
  dsimp only [t74387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113268_ok]
  decide +kernel
def t74386 : CertTree := (.advance 8 10 t113267)
theorem t74386_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,9,0,4,6] [] [] t74386 = true := by
  dsimp only [t74386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113267_ok]
  decide +kernel
def t74385 : CertTree := (.conflictDup 0 3 4 6)
theorem t74385_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,0,0,4,6] [] [] t74385 = true := by
  decide +kernel
def t74384 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t74384_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,0,4,6] [9] [] t74384 = true := by
  decide +kernel
def t74383 : CertTree := (.advance 8 10 t113266)
theorem t74383_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,9,8,4,6] [] [] t74383 = true := by
  dsimp only [t74383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113266_ok]
  decide +kernel
def t74382 : CertTree := (.advance 8 10 t113265)
theorem t74382_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,0,8,4,6] [] [] t74382 = true := by
  dsimp only [t74382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113265_ok]
  decide +kernel
def t74381 : CertTree := (.conflictDup 1 4 7 10)
theorem t74381_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,0,8,4,6] [] [] t74381 = true := by
  decide +kernel
def t74380 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74380_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,0,8,4,6] [9] [] t74380 = true := by
  decide +kernel
def t74379 : CertTree := (.conflictDup 5 7 7 9)
theorem t74379_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,9,4,6] [] [] t74379 = true := by
  decide +kernel
def t74378 : CertTree := (.advance 8 10 t113264)
theorem t74378_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,8,0,4,6] [] [] t74378 = true := by
  dsimp only [t74378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113264_ok]
  decide +kernel
def t74377 : CertTree := (.advance 8 10 t113263)
theorem t74377_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,8,0,4,6] [] [] t74377 = true := by
  dsimp only [t74377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113263_ok]
  decide +kernel
def t74376 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t74376_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,0,4,6] [9] [] t74376 = true := by
  decide +kernel
def t74375 : CertTree := (.conflictDup 4 6 7 9)
theorem t74375_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,9,4,6] [] [] t74375 = true := by
  decide +kernel
def t74374 : CertTree := (.advance 8 10 t113262)
theorem t74374_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,9,0,4,6] [] [] t74374 = true := by
  dsimp only [t74374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113262_ok]
  decide +kernel
def t74373 : CertTree := (.dual 10000 [(3333,p 0x99e39cc),(3334,p 0x2239ce)] [])
theorem t74373_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,0,0,4,6] [] [] t74373 = true := by
  decide +kernel
def t74372 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t74372_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,0,4,6] [9] [] t74372 = true := by
  decide +kernel
def t74371 : CertTree := (.conflictDup 4 6 6 8)
theorem t74371_ok : checkTreeNode 11 72 10 [1,2,0,0,9,5,8,6,4,7] [] [] t74371 = true := by
  decide +kernel
def t74370 : CertTree := (.advance 7 9 t113261)
theorem t74370_ok : checkTreeNode 11 72 10 [1,2,0,9,0,5,8,6,4,7] [] [] t74370 = true := by
  dsimp only [t74370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113261_ok]
  decide +kernel
def t74369 : CertTree := (.conflictDup 1 3 8 10)
theorem t74369_ok : checkTreeNode 11 72 10 [1,2,9,0,0,5,8,6,4,7] [] [] t74369 = true := by
  decide +kernel
def t74368 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74368_ok : checkTreeNode 11 72 10 [1,2,0,0,0,5,8,6,4,7] [9] [] t74368 = true := by
  decide +kernel
def t74367 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t74367_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,9,6,4,7] [] [] t74367 = true := by
  decide +kernel
def t74366 : CertTree := (.conflictDup 3 5 7 10)
theorem t74366_ok : checkTreeNode 11 72 10 [1,2,0,9,8,5,0,6,4,7] [] [] t74366 = true := by
  decide +kernel
def t74365 : CertTree := (.conflictDup 1 3 8 10)
theorem t74365_ok : checkTreeNode 11 72 10 [1,2,9,0,8,5,0,6,4,7] [] [] t74365 = true := by
  decide +kernel
def t74364 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t74364_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,0,6,4,7] [9] [] t74364 = true := by
  decide +kernel
def t74363 : CertTree := (.advance 7 9 t113260)
theorem t74363_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,9,6,4,7] [] [] t74363 = true := by
  dsimp only [t74363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113260_ok]
  decide +kernel
def t74362 : CertTree := (.conflictDup 3 5 7 10)
theorem t74362_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,0,6,4,7] [] [] t74362 = true := by
  decide +kernel
def t74361 : CertTree := (.conflictDup 1 3 8 10)
theorem t74361_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,0,6,4,7] [] [] t74361 = true := by
  decide +kernel
def t74360 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74360_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,0,6,4,7] [9] [] t74360 = true := by
  decide +kernel
def t74359 : CertTree := (.advance 7 9 t113259)
theorem t74359_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,6,4,9] [] [] t74359 = true := by
  dsimp only [t74359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113259_ok]
  decide +kernel
def t74358 : CertTree := (.conflictDup 3 5 6 8)
theorem t74358_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,9,6,4,0] [] [] t74358 = true := by
  decide +kernel
def t74357 : CertTree := (.conflictDup 0 3 4 6)
theorem t74357_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,0,6,4,0] [] [] t74357 = true := by
  decide +kernel
def t74356 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74356_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,6,4,0] [9] [] t74356 = true := by
  decide +kernel
def t74355 : CertTree := (.advance 7 9 t113258)
theorem t74355_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,9,6,4,8] [] [] t74355 = true := by
  dsimp only [t74355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113258_ok]
  decide +kernel
def t74354 : CertTree := (.advance 7 9 t113257)
theorem t74354_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,0,6,4,8] [] [] t74354 = true := by
  dsimp only [t74354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113257_ok]
  decide +kernel
def t74353 : CertTree := (.conflictDup 0 3 8 10)
theorem t74353_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,0,6,4,8] [] [] t74353 = true := by
  decide +kernel
def t74352 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74352_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,0,6,4,8] [9] [] t74352 = true := by
  decide +kernel
def t74351 : CertTree := (.conflictDup 4 6 8 10)
theorem t74351_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,6,4,9] [] [] t74351 = true := by
  decide +kernel
def t74350 : CertTree := (.conflictDup 3 5 6 8)
theorem t74350_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,9,6,4,0] [] [] t74350 = true := by
  decide +kernel
def t74349 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74349_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,0,6,4,0] [] [] t74349 = true := by
  decide +kernel
def t74348 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74348_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,6,4,0] [9] [] t74348 = true := by
  decide +kernel
def t74347 : CertTree := (.branch false t113254 [(2,t113255),(7,t113256)])
theorem t74347_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,6,0,4,9] [] [] t74347 = true := by
  dsimp only [t74347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113254_ok,t113255_ok,t113256_ok]
  decide +kernel
def t74346 : CertTree := (.conflictDup 3 5 6 8)
theorem t74346_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,6,9,4,0] [] [] t74346 = true := by
  decide +kernel
def t74345 : CertTree := (.conflictDup 1 3 5 7)
theorem t74345_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,6,0,4,0] [] [] t74345 = true := by
  decide +kernel
def t74344 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74344_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,6,0,4,0] [9] [] t74344 = true := by
  decide +kernel
def t74343 : CertTree := (.branch false t113251 [(2,t113252),(4,t113253)])
theorem t74343_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,6,9,4,8] [] [] t74343 = true := by
  dsimp only [t74343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113251_ok,t113252_ok,t113253_ok]
  decide +kernel
def t74342 : CertTree := (.branch false t113248 [(2,t113249),(7,t113250)])
theorem t74342_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,6,0,4,8] [] [] t74342 = true := by
  dsimp only [t74342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113248_ok,t113249_ok,t113250_ok]
  decide +kernel
def t74341 : CertTree := (.conflictDup 0 3 8 10)
theorem t74341_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,6,0,4,8] [] [] t74341 = true := by
  decide +kernel
def t74340 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74340_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,6,0,4,8] [9] [] t74340 = true := by
  decide +kernel
def t74339 : CertTree := (.conflictDup 4 6 8 10)
theorem t74339_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,6,0,4,9] [] [] t74339 = true := by
  decide +kernel
def t74338 : CertTree := (.conflictDup 4 6 7 9)
theorem t74338_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,6,9,4,0] [] [] t74338 = true := by
  decide +kernel
def t74337 : CertTree := (.conflictDup 1 3 5 7)
theorem t74337_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,6,0,4,0] [] [] t74337 = true := by
  decide +kernel
def t74336 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74336_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,6,0,4,0] [9] [] t74336 = true := by
  decide +kernel
def t74335 : CertTree := (.branch false t113245 [(2,t113246),(7,t113247)])
theorem t74335_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,7,0,4,9] [] [] t74335 = true := by
  dsimp only [t74335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113245_ok,t113246_ok,t113247_ok]
  decide +kernel
def t74334 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74334_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,7,9,4,0] [] [] t74334 = true := by
  decide +kernel
def t74333 : CertTree := (.conflictDup 0 3 5 7)
theorem t74333_ok : checkTreeNode 11 72 10 [1,2,9,8,6,5,7,0,4,0] [] [] t74333 = true := by
  decide +kernel
def t74332 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74332_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,7,0,4,0] [9] [] t74332 = true := by
  decide +kernel
def t74331 : CertTree := (.conflictDup 3 5 7 9)
theorem t74331_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,9,4,8] [] [] t74331 = true := by
  decide +kernel
def t74330 : CertTree := (.branch false t113242 [(2,t113243),(7,t113244)])
theorem t74330_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,9,0,4,8] [] [] t74330 = true := by
  dsimp only [t74330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113242_ok,t113243_ok,t113244_ok]
  decide +kernel
def t74329 : CertTree := (.conflictDup 0 3 8 10)
theorem t74329_ok : checkTreeNode 11 72 10 [1,2,9,7,6,5,0,0,4,8] [] [] t74329 = true := by
  decide +kernel
def t74328 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t74328_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,0,4,8] [9] [] t74328 = true := by
  decide +kernel
def t74327 : CertTree := (.conflictDup 3 5 8 10)
theorem t74327_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,8,4,9] [] [] t74327 = true := by
  decide +kernel
def t74326 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74326_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,9,8,4,0] [] [] t74326 = true := by
  decide +kernel
def t74325 : CertTree := (.conflictDup 0 3 7 9)
theorem t74325_ok : checkTreeNode 11 72 10 [1,2,9,7,6,5,0,8,4,0] [] [] t74325 = true := by
  decide +kernel
def t74324 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74324_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,8,4,0] [9] [] t74324 = true := by
  decide +kernel
def t74323 : CertTree := (.branch false t113239 [(2,t113240),(4,t113241)])
theorem t74323_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,9,8,4,7] [] [] t74323 = true := by
  dsimp only [t74323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113239_ok,t113240_ok,t113241_ok]
  decide +kernel
def t74322 : CertTree := (.branch false t113236 [(2,t113237),(6,t113238)])
theorem t74322_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,0,8,4,7] [] [] t74322 = true := by
  dsimp only [t74322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113236_ok,t113237_ok,t113238_ok]
  decide +kernel
def t74321 : CertTree := (.conflictDup 1 3 8 10)
theorem t74321_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,0,8,4,7] [] [] t74321 = true := by
  decide +kernel
def t74320 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74320_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,0,8,4,7] [9] [] t74320 = true := by
  decide +kernel
def t74319 : CertTree := (.conflictDup 5 7 7 9)
theorem t74319_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,9,4,7] [] [] t74319 = true := by
  decide +kernel
def t74318 : CertTree := (.branch false t113233 [(2,t113234),(7,t113235)])
theorem t74318_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,8,0,4,7] [] [] t74318 = true := by
  dsimp only [t74318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113233_ok,t113234_ok,t113235_ok]
  decide +kernel
def t74317 : CertTree := (.conflictDup 1 3 8 10)
theorem t74317_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,8,0,4,7] [] [] t74317 = true := by
  decide +kernel
def t74316 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74316_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,0,4,7] [9] [] t74316 = true := by
  decide +kernel
def t74315 : CertTree := (.conflictDup 4 6 7 9)
theorem t74315_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,9,4,7] [] [] t74315 = true := by
  decide +kernel
def t74314 : CertTree := (.conflictDup 3 5 5 7)
theorem t74314_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,9,0,4,7] [] [] t74314 = true := by
  decide +kernel
def t74313 : CertTree := (.conflictDup 1 3 8 10)
theorem t74313_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,0,0,4,7] [] [] t74313 = true := by
  decide +kernel
def t74312 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t74312_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,0,4,7] [9] [] t74312 = true := by
  decide +kernel
def t74311 : CertTree := (.branch false t113230 [(2,t113231),(4,t113232)])
theorem t74311_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,9,7,4,8] [] [] t74311 = true := by
  dsimp only [t74311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113230_ok,t113231_ok,t113232_ok]
  decide +kernel
def t74310 : CertTree := (.branch false t113227 [(2,t113228),(6,t113229)])
theorem t74310_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,0,7,4,8] [] [] t74310 = true := by
  dsimp only [t74310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113227_ok,t113228_ok,t113229_ok]
  decide +kernel
def t74309 : CertTree := (.conflictDup 0 3 8 10)
theorem t74309_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,0,7,4,8] [] [] t74309 = true := by
  decide +kernel
def t74308 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74308_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,0,7,4,8] [9] [] t74308 = true := by
  decide +kernel
def t74307 : CertTree := (.conflictDup 4 6 8 10)
theorem t74307_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,7,4,9] [] [] t74307 = true := by
  decide +kernel
def t74306 : CertTree := (.conflictDup 3 5 5 7)
theorem t74306_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,9,7,4,0] [] [] t74306 = true := by
  decide +kernel
def t74305 : CertTree := (.conflictDup 1 3 7 9)
theorem t74305_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,0,7,4,0] [] [] t74305 = true := by
  decide +kernel
def t74304 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74304_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,7,4,0] [9] [] t74304 = true := by
  decide +kernel
def t74303 : CertTree := (.conflictDup 4 6 8 10)
theorem t74303_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,7,0,4,9] [] [] t74303 = true := by
  decide +kernel
def t74302 : CertTree := (.conflictDup 4 6 7 9)
theorem t74302_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,7,9,4,0] [] [] t74302 = true := by
  decide +kernel
def t74301 : CertTree := (.conflictDup 0 3 5 7)
theorem t74301_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,7,0,4,0] [] [] t74301 = true := by
  decide +kernel
def t74300 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74300_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,7,0,4,0] [9] [] t74300 = true := by
  decide +kernel
def t41738 : CertTree := (.branch false t74408 [(2,t74409),(3,t74410),(4,t74411)])
theorem t41738_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,8,7,4,6] [] [] t41738 = true := by
  dsimp only [t41738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74408_ok,t74409_ok,t74410_ok,t74411_ok]
  decide +kernel
def t41737 : CertTree := (.branch false t74404 [(2,t74405),(3,t74406),(6,t74407)])
theorem t41737_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,0,7,4,6] [] [] t41737 = true := by
  dsimp only [t41737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74404_ok,t74405_ok,t74406_ok,t74407_ok]
  decide +kernel
def t41736 : CertTree := (.branch false t74400 [(2,t74401),(4,t74402),(6,t74403)])
theorem t41736_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,0,7,4,6] [] [] t41736 = true := by
  dsimp only [t41736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74400_ok,t74401_ok,t74402_ok,t74403_ok]
  decide +kernel
def t41735 : CertTree := (.conflictDup 1 3 8 10)
theorem t41735_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,0,7,4,6] [] [] t41735 = true := by
  decide +kernel
def t41734 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41734_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,0,7,4,6] [8] [] t41734 = true := by
  decide +kernel
def t41733 : CertTree := (.conflictDup 5 7 7 9)
theorem t41733_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,8,4,6] [] [] t41733 = true := by
  decide +kernel
def t41732 : CertTree := (.branch false t74396 [(2,t74397),(3,t74398),(7,t74399)])
theorem t41732_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,7,0,4,6] [] [] t41732 = true := by
  dsimp only [t41732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74396_ok,t74397_ok,t74398_ok,t74399_ok]
  decide +kernel
def t41731 : CertTree := (.branch false t74392 [(2,t74393),(4,t74394),(7,t74395)])
theorem t41731_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,7,0,4,6] [] [] t41731 = true := by
  dsimp only [t41731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74392_ok,t74393_ok,t74394_ok,t74395_ok]
  decide +kernel
def t41730 : CertTree := (.conflictDup 1 3 8 10)
theorem t41730_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,7,0,4,6] [] [] t41730 = true := by
  decide +kernel
def t41729 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t41729_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,0,4,6] [8] [] t41729 = true := by
  decide +kernel
def t41728 : CertTree := (.conflictDup 4 6 7 9)
theorem t41728_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,8,4,6] [] [] t41728 = true := by
  decide +kernel
def t41727 : CertTree := (.branch false t74388 [(2,t74389),(3,t74390),(7,t74391)])
theorem t41727_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,8,0,4,6] [] [] t41727 = true := by
  dsimp only [t41727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74388_ok,t74389_ok,t74390_ok,t74391_ok]
  decide +kernel
def t41726 : CertTree := (.branch false t74384 [(2,t74385),(6,t74386),(7,t74387)])
theorem t41726_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,0,0,4,6] [] [] t41726 = true := by
  dsimp only [t41726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74384_ok,t74385_ok,t74386_ok,t74387_ok]
  decide +kernel
def t41725 : CertTree := (.conflictDup 1 3 8 10)
theorem t41725_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,0,0,4,6] [] [] t41725 = true := by
  decide +kernel
def t41724 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t41724_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,0,4,6] [8] [] t41724 = true := by
  decide +kernel
def t41723 : CertTree := (.branch false t74380 [(2,t74381),(4,t74382),(6,t74383)])
theorem t41723_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,8,4,6] [] [] t41723 = true := by
  dsimp only [t41723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74380_ok,t74381_ok,t74382_ok,t74383_ok]
  decide +kernel
def t41722 : CertTree := (.branch false t74376 [(2,t74377),(4,t74378),(7,t74379)])
theorem t41722_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,8,0,4,6] [] [] t41722 = true := by
  dsimp only [t41722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74376_ok,t74377_ok,t74378_ok,t74379_ok]
  decide +kernel
def t41721 : CertTree := (.branch false t74372 [(2,t74373),(6,t74374),(7,t74375)])
theorem t41721_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,0,0,4,6] [] [] t41721 = true := by
  dsimp only [t41721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74372_ok,t74373_ok,t74374_ok,t74375_ok]
  decide +kernel
def t41720 : CertTree := (.conflictDup 1 3 8 10)
theorem t41720_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,0,0,4,6] [] [] t41720 = true := by
  decide +kernel
def t41719 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t41719_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,0,4,6] [8] [] t41719 = true := by
  decide +kernel
def t41718 : CertTree := (.branch false t74368 [(2,t74369),(3,t74370),(4,t74371)])
theorem t41718_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,8,6,4,7] [] [] t41718 = true := by
  dsimp only [t41718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74368_ok,t74369_ok,t74370_ok,t74371_ok]
  decide +kernel
def t41717 : CertTree := (.branch false t74364 [(2,t74365),(3,t74366),(6,t74367)])
theorem t41717_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,0,6,4,7] [] [] t41717 = true := by
  dsimp only [t41717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74364_ok,t74365_ok,t74366_ok,t74367_ok]
  decide +kernel
def t41716 : CertTree := (.branch false t74360 [(2,t74361),(4,t74362),(6,t74363)])
theorem t41716_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,0,6,4,7] [] [] t41716 = true := by
  dsimp only [t41716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74360_ok,t74361_ok,t74362_ok,t74363_ok]
  decide +kernel
def t41715 : CertTree := (.conflictDup 0 3 8 10)
theorem t41715_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,0,6,4,7] [] [] t41715 = true := by
  decide +kernel
def t41714 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41714_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,0,6,4,7] [8] [] t41714 = true := by
  decide +kernel
def t41713 : CertTree := (.conflictDup 4 6 8 10)
theorem t41713_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,6,4,8] [] [] t41713 = true := by
  decide +kernel
def t41712 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41712_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,8,6,4,0] [] [] t41712 = true := by
  decide +kernel
def t41711 : CertTree := (.branch false t74356 [(2,t74357),(6,t74358),(9,t74359)])
theorem t41711_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,0,6,4,0] [] [] t41711 = true := by
  dsimp only [t41711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74356_ok,t74357_ok,t74358_ok,t74359_ok]
  decide +kernel
def t41710 : CertTree := (.conflictDup 1 3 7 9)
theorem t41710_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,0,6,4,0] [] [] t41710 = true := by
  decide +kernel
def t41709 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41709_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,6,4,0] [8] [] t41709 = true := by
  decide +kernel
def t41708 : CertTree := (.branch false t74352 [(2,t74353),(4,t74354),(6,t74355)])
theorem t41708_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,6,4,8] [] [] t41708 = true := by
  dsimp only [t41708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74352_ok,t74353_ok,t74354_ok,t74355_ok]
  decide +kernel
def t41707 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41707_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,8,6,4,0] [] [] t41707 = true := by
  decide +kernel
def t41706 : CertTree := (.branch false t74348 [(2,t74349),(6,t74350),(9,t74351)])
theorem t41706_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,0,6,4,0] [] [] t41706 = true := by
  dsimp only [t41706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74348_ok,t74349_ok,t74350_ok,t74351_ok]
  decide +kernel
def t41705 : CertTree := (.conflictDup 1 3 7 9)
theorem t41705_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,0,6,4,0] [] [] t41705 = true := by
  decide +kernel
def t41704 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41704_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,6,4,0] [8] [] t41704 = true := by
  decide +kernel
def t41703 : CertTree := (.conflictDup 4 6 8 10)
theorem t41703_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,6,0,4,8] [] [] t41703 = true := by
  decide +kernel
def t41702 : CertTree := (.conflictDup 4 6 7 9)
theorem t41702_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,6,8,4,0] [] [] t41702 = true := by
  decide +kernel
def t41701 : CertTree := (.branch false t74344 [(2,t74345),(7,t74346),(9,t74347)])
theorem t41701_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,6,0,4,0] [] [] t41701 = true := by
  dsimp only [t41701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74344_ok,t74345_ok,t74346_ok,t74347_ok]
  decide +kernel
def t41700 : CertTree := (.conflictDup 0 3 5 7)
theorem t41700_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,6,0,4,0] [] [] t41700 = true := by
  decide +kernel
def t41699 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41699_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,6,0,4,0] [8] [] t41699 = true := by
  decide +kernel
def t41698 : CertTree := (.branch false t74340 [(2,t74341),(4,t74342),(7,t74343)])
theorem t41698_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,6,0,4,8] [] [] t41698 = true := by
  dsimp only [t41698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74340_ok,t74341_ok,t74342_ok,t74343_ok]
  decide +kernel
def t41697 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41697_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,6,8,4,0] [] [] t41697 = true := by
  decide +kernel
def t41696 : CertTree := (.branch false t74336 [(2,t74337),(7,t74338),(9,t74339)])
theorem t41696_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,6,0,4,0] [] [] t41696 = true := by
  dsimp only [t41696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74336_ok,t74337_ok,t74338_ok,t74339_ok]
  decide +kernel
def t41695 : CertTree := (.conflictDup 0 3 5 7)
theorem t41695_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,6,0,4,0] [] [] t41695 = true := by
  decide +kernel
def t41694 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41694_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,6,0,4,0] [8] [] t41694 = true := by
  decide +kernel
def t41693 : CertTree := (.conflictDup 5 7 8 10)
theorem t41693_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,7,0,4,8] [] [] t41693 = true := by
  decide +kernel
def t41692 : CertTree := (.conflictDup 5 7 7 9)
theorem t41692_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,7,8,4,0] [] [] t41692 = true := by
  decide +kernel
def t41691 : CertTree := (.branch false t74332 [(2,t74333),(7,t74334),(9,t74335)])
theorem t41691_ok : checkTreeNode 11 72 9 [1,2,0,8,6,5,7,0,4,0] [] [] t41691 = true := by
  dsimp only [t41691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74332_ok,t74333_ok,t74334_ok,t74335_ok]
  decide +kernel
def t41690 : CertTree := (.conflictDup 0 3 4 6)
theorem t41690_ok : checkTreeNode 11 72 9 [1,2,8,0,6,5,7,0,4,0] [] [] t41690 = true := by
  decide +kernel
def t41689 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41689_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,7,0,4,0] [8] [] t41689 = true := by
  decide +kernel
def t41688 : CertTree := (.branch false t74328 [(2,t74329),(6,t74330),(7,t74331)])
theorem t41688_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,0,4,8] [] [] t41688 = true := by
  dsimp only [t41688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74328_ok,t74329_ok,t74330_ok,t74331_ok]
  decide +kernel
def t41687 : CertTree := (.branch false t74324 [(2,t74325),(6,t74326),(9,t74327)])
theorem t41687_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,8,4,0] [] [] t41687 = true := by
  dsimp only [t41687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74324_ok,t74325_ok,t74326_ok,t74327_ok]
  decide +kernel
def t41686 : CertTree := (.conflictDup 3 5 5 7)
theorem t41686_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,8,0,4,0] [] [] t41686 = true := by
  decide +kernel
def t41685 : CertTree := (.conflictDup 0 3 4 6)
theorem t41685_ok : checkTreeNode 11 72 9 [1,2,8,7,6,5,0,0,4,0] [] [] t41685 = true := by
  decide +kernel
def t41684 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t41684_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,0,4,0] [8] [] t41684 = true := by
  decide +kernel
def t41683 : CertTree := (.branch false t74320 [(2,t74321),(4,t74322),(6,t74323)])
theorem t41683_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,8,4,7] [] [] t41683 = true := by
  dsimp only [t41683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74320_ok,t74321_ok,t74322_ok,t74323_ok]
  decide +kernel
def t41682 : CertTree := (.branch false t74316 [(2,t74317),(4,t74318),(7,t74319)])
theorem t41682_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,8,0,4,7] [] [] t41682 = true := by
  dsimp only [t41682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74316_ok,t74317_ok,t74318_ok,t74319_ok]
  decide +kernel
def t41681 : CertTree := (.branch false t74312 [(2,t74313),(6,t74314),(7,t74315)])
theorem t41681_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,0,0,4,7] [] [] t41681 = true := by
  dsimp only [t41681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74312_ok,t74313_ok,t74314_ok,t74315_ok]
  decide +kernel
def t41680 : CertTree := (.conflictDup 0 3 8 10)
theorem t41680_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,0,0,4,7] [] [] t41680 = true := by
  decide +kernel
def t41679 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t41679_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,0,4,7] [8] [] t41679 = true := by
  decide +kernel
def t41678 : CertTree := (.branch false t74308 [(2,t74309),(4,t74310),(6,t74311)])
theorem t41678_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,7,4,8] [] [] t41678 = true := by
  dsimp only [t41678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74308_ok,t74309_ok,t74310_ok,t74311_ok]
  decide +kernel
def t41677 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t41677_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,8,7,4,0] [] [] t41677 = true := by
  decide +kernel
def t41676 : CertTree := (.branch false t74304 [(2,t74305),(6,t74306),(9,t74307)])
theorem t41676_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,0,7,4,0] [] [] t41676 = true := by
  dsimp only [t41676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74304_ok,t74305_ok,t74306_ok,t74307_ok]
  decide +kernel
def t41675 : CertTree := (.conflictDup 0 3 7 9)
theorem t41675_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,0,7,4,0] [] [] t41675 = true := by
  decide +kernel
def t41674 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41674_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,7,4,0] [8] [] t41674 = true := by
  decide +kernel
def t41673 : CertTree := (.conflictDup 5 7 8 10)
theorem t41673_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,7,0,4,8] [] [] t41673 = true := by
  decide +kernel
def t41672 : CertTree := (.conflictDup 5 7 7 9)
theorem t41672_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,7,8,4,0] [] [] t41672 = true := by
  decide +kernel
def t41671 : CertTree := (.branch false t74300 [(2,t74301),(7,t74302),(9,t74303)])
theorem t41671_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,7,0,4,0] [] [] t41671 = true := by
  dsimp only [t41671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74300_ok,t74301_ok,t74302_ok,t74303_ok]
  decide +kernel
def t41670 : CertTree := (.dual 3 [(1,p 0xa94a49321071a2948)] [])
theorem t41670_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,7,0,4,0] [] [] t41670 = true := by
  decide +kernel
def t41669 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41669_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,7,0,4,0] [8] [] t41669 = true := by
  decide +kernel
def t41668 : CertTree := (.conflictDup 4 6 8 10)
theorem t41668_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,0,4,8] [] [] t41668 = true := by
  decide +kernel
def t41667 : CertTree := (.conflictDup 4 6 7 9)
theorem t41667_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,8,4,0] [] [] t41667 = true := by
  decide +kernel
def t41666 : CertTree := (.conflictDup 3 5 5 7)
theorem t41666_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,8,0,4,0] [] [] t41666 = true := by
  decide +kernel
def t41665 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t41665_ok : checkTreeNode 11 72 9 [1,2,8,6,7,5,0,0,4,0] [] [] t41665 = true := by
  decide +kernel
def t41664 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t41664_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,0,4,0] [8] [] t41664 = true := by
  decide +kernel
def t19955 : CertTree := (.branch false t41734 [(2,t41735),(3,t41736),(4,t41737),(6,t41738)])
theorem t19955_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,7,4,6] [] [] t19955 = true := by
  dsimp only [t19955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41734_ok,t41735_ok,t41736_ok,t41737_ok,t41738_ok]
  decide +kernel
def t19954 : CertTree := (.branch false t41729 [(2,t41730),(3,t41731),(4,t41732),(7,t41733)])
theorem t19954_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,7,0,4,6] [] [] t19954 = true := by
  dsimp only [t19954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41729_ok,t41730_ok,t41731_ok,t41732_ok,t41733_ok]
  decide +kernel
def t19953 : CertTree := (.branch false t41724 [(2,t41725),(3,t41726),(6,t41727),(7,t41728)])
theorem t19953_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,0,0,4,6] [] [] t19953 = true := by
  dsimp only [t19953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41724_ok,t41725_ok,t41726_ok,t41727_ok,t41728_ok]
  decide +kernel
def t19952 : CertTree := (.branch false t41719 [(2,t41720),(4,t41721),(6,t41722),(7,t41723)])
theorem t19952_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,0,0,4,6] [] [] t19952 = true := by
  dsimp only [t19952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41719_ok,t41720_ok,t41721_ok,t41722_ok,t41723_ok]
  decide +kernel
def t19951 : CertTree := (.conflictDup 0 3 8 10)
theorem t19951_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,0,0,4,6] [] [] t19951 = true := by
  decide +kernel
def t19950 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t19950_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,0,4,6] [7] [] t19950 = true := by
  decide +kernel
def t19949 : CertTree := (.branch false t41714 [(2,t41715),(3,t41716),(4,t41717),(6,t41718)])
theorem t19949_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,6,4,7] [] [] t19949 = true := by
  dsimp only [t19949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41714_ok,t41715_ok,t41716_ok,t41717_ok,t41718_ok]
  decide +kernel
def t19948 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19948_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,7,6,4,0] [] [] t19948 = true := by
  decide +kernel
def t19947 : CertTree := (.branch false t41709 [(2,t41710),(3,t41711),(6,t41712),(9,t41713)])
theorem t19947_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,0,6,4,0] [] [] t19947 = true := by
  dsimp only [t19947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41709_ok,t41710_ok,t41711_ok,t41712_ok,t41713_ok]
  decide +kernel
def t19946 : CertTree := (.branch false t41704 [(2,t41705),(4,t41706),(6,t41707),(9,t41708)])
theorem t19946_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,0,6,4,0] [] [] t19946 = true := by
  dsimp only [t19946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41704_ok,t41705_ok,t41706_ok,t41707_ok,t41708_ok]
  decide +kernel
def t19945 : CertTree := (.conflictDup 0 3 7 9)
theorem t19945_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,0,6,4,0] [] [] t19945 = true := by
  decide +kernel
def t19944 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t19944_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,6,4,0] [7] [] t19944 = true := by
  decide +kernel
def t19943 : CertTree := (.conflictDup 5 7 8 10)
theorem t19943_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,6,0,4,7] [] [] t19943 = true := by
  decide +kernel
def t19942 : CertTree := (.conflictDup 5 7 7 9)
theorem t19942_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,6,7,4,0] [] [] t19942 = true := by
  decide +kernel
def t19941 : CertTree := (.branch false t41699 [(2,t41700),(3,t41701),(7,t41702),(9,t41703)])
theorem t19941_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,6,0,4,0] [] [] t19941 = true := by
  dsimp only [t19941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41699_ok,t41700_ok,t41701_ok,t41702_ok,t41703_ok]
  decide +kernel
def t19940 : CertTree := (.branch false t41694 [(2,t41695),(4,t41696),(7,t41697),(9,t41698)])
theorem t19940_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,6,0,4,0] [] [] t19940 = true := by
  dsimp only [t19940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41694_ok,t41695_ok,t41696_ok,t41697_ok,t41698_ok]
  decide +kernel
def t19939 : CertTree := (.dual 10005 [(233,p 0x1529492a520e29062678e41862083102),(581,p 0x152949264a0e21061e58841842082102),(349,p 0xa94a49321071a2108),(3488,p 0x2a52922108162108)] [])
theorem t19939_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,6,0,4,0] [] [] t19939 = true := by
  decide +kernel
def t19938 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t19938_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,6,0,4,0] [7] [] t19938 = true := by
  decide +kernel
def t19937 : CertTree := (.conflictDup 4 6 8 10)
theorem t19937_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,0,4,7] [] [] t19937 = true := by
  decide +kernel
def t19936 : CertTree := (.conflictDup 4 6 7 9)
theorem t19936_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,7,4,0] [] [] t19936 = true := by
  decide +kernel
def t19935 : CertTree := (.branch false t41689 [(2,t41690),(3,t41691),(7,t41692),(9,t41693)])
theorem t19935_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,7,0,4,0] [] [] t19935 = true := by
  dsimp only [t19935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41689_ok,t41690_ok,t41691_ok,t41692_ok,t41693_ok]
  decide +kernel
def t19934 : CertTree := (.branch false t41684 [(2,t41685),(6,t41686),(7,t41687),(9,t41688)])
theorem t19934_ok : checkTreeNode 11 72 8 [1,2,0,7,6,5,0,0,4,0] [] [] t19934 = true := by
  dsimp only [t19934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41684_ok,t41685_ok,t41686_ok,t41687_ok,t41688_ok]
  decide +kernel
def t19933 : CertTree := (.dual 10005 [(455,p 0x1529492aa92730939478c41862083102),(2727,p 0x2a52924c739c2108),(1363,p 0xa94a48739c2108)] [])
theorem t19933_ok : checkTreeNode 11 72 8 [1,2,7,0,6,5,0,0,4,0] [] [] t19933 = true := by
  decide +kernel
def t19932 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t19932_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,0,4,0] [7] [] t19932 = true := by
  decide +kernel
def t19931 : CertTree := (.branch false t41679 [(2,t41680),(4,t41681),(6,t41682),(7,t41683)])
theorem t19931_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,0,4,7] [] [] t19931 = true := by
  dsimp only [t19931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41679_ok,t41680_ok,t41681_ok,t41682_ok,t41683_ok]
  decide +kernel
def t19930 : CertTree := (.branch false t41674 [(2,t41675),(4,t41676),(6,t41677),(9,t41678)])
theorem t19930_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,7,4,0] [] [] t19930 = true := by
  dsimp only [t19930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41674_ok,t41675_ok,t41676_ok,t41677_ok,t41678_ok]
  decide +kernel
def t19929 : CertTree := (.branch false t41669 [(2,t41670),(4,t41671),(7,t41672),(9,t41673)])
theorem t19929_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,7,0,4,0] [] [] t19929 = true := by
  dsimp only [t19929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41669_ok,t41670_ok,t41671_ok,t41672_ok,t41673_ok]
  decide +kernel
def t19928 : CertTree := (.branch false t41664 [(2,t41665),(6,t41666),(7,t41667),(9,t41668)])
theorem t19928_ok : checkTreeNode 11 72 8 [1,2,0,6,7,5,0,0,4,0] [] [] t19928 = true := by
  dsimp only [t19928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41664_ok,t41665_ok,t41666_ok,t41667_ok,t41668_ok]
  decide +kernel
def t19927 : CertTree := (.dual 10000 [(294,p 0xa94a49554739878a520528c2944),(1471,p 0x2a52925511ce61e2948),(588,p 0xa94a4953c7398314a),(294,p 0x2a52924c739c294a),(882,p 0xa94a48739c294a)] [])
theorem t19927_ok : checkTreeNode 11 72 8 [1,2,7,6,0,5,0,0,4,0] [] [] t19927 = true := by
  decide +kernel
def t19926 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t19926_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,0,4,0] [7] [] t19926 = true := by
  decide +kernel
def t7149 : CertTree := (.branch false t19950 [(2,t19951),(3,t19952),(4,t19953),(6,t19954),(7,t19955)])
theorem t7149_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,0,4,6] [] [] t7149 = true := by
  dsimp only [t7149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19950_ok,t19951_ok,t19952_ok,t19953_ok,t19954_ok,t19955_ok]
  decide +kernel
def t7148 : CertTree := (.branch false t19944 [(2,t19945),(3,t19946),(4,t19947),(6,t19948),(9,t19949)])
theorem t7148_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,6,4,0] [] [] t7148 = true := by
  dsimp only [t7148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19944_ok,t19945_ok,t19946_ok,t19947_ok,t19948_ok,t19949_ok]
  decide +kernel
def t7147 : CertTree := (.branch false t19938 [(2,t19939),(3,t19940),(4,t19941),(7,t19942),(9,t19943)])
theorem t7147_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,6,0,4,0] [] [] t7147 = true := by
  dsimp only [t7147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19938_ok,t19939_ok,t19940_ok,t19941_ok,t19942_ok,t19943_ok]
  decide +kernel
def t7146 : CertTree := (.branch false t19932 [(2,t19933),(3,t19934),(6,t19935),(7,t19936),(9,t19937)])
theorem t7146_ok : checkTreeNode 11 72 7 [1,2,0,0,6,5,0,0,4,0] [] [] t7146 = true := by
  dsimp only [t7146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19932_ok,t19933_ok,t19934_ok,t19935_ok,t19936_ok,t19937_ok]
  decide +kernel
def t7145 : CertTree := (.branch false t19926 [(2,t19927),(4,t19928),(6,t19929),(7,t19930),(9,t19931)])
theorem t7145_ok : checkTreeNode 11 72 7 [1,2,0,6,0,5,0,0,4,0] [] [] t7145 = true := by
  dsimp only [t7145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19926_ok,t19927_ok,t19928_ok,t19929_ok,t19930_ok,t19931_ok]
  decide +kernel
def t7144 : CertTree := (.dual 8 [(1,p 0x2a52924cf1ce61a58841842082102),(2,p 0x2a52924cf1ce61a2108),(1,p 0x2a52924cf1ce6162108)] [])
theorem t7144_ok : checkTreeNode 11 72 7 [1,2,6,0,0,5,0,0,4,0] [] [] t7144 = true := by
  decide +kernel
def t7143 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t7143_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,0,4,0] [6] [] t7143 = true := by
  decide +kernel
def t2209 : CertTree := (.conflictDup 2 4 8 10)
theorem t2209_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,0,0,3,4] [] [] t2209 = true := by
  decide +kernel
def t2208 : CertTree := (.conflictDup 1 3 8 10)
theorem t2208_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,0,0,3,4] [] [] t2208 = true := by
  decide +kernel
def t2207 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t2207_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,0,3,4] [5] [] t2207 = true := by
  decide +kernel
def t2024 : CertTree := (.dual 1 [(1,p 0x2689e6962108)] [])
theorem t2024_ok : checkTreeNode 11 72 6 [1,2,5,0,0,0,0,0,0,4] [] [] t2024 = true := by
  decide +kernel
def t2023 : CertTree := (.dual 30 [(1,p 0x55555544f34518828c2),(2,p 0x5555513cd2c418820c2),(2,p 0x5553cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t2023_ok : checkTreeNode 11 72 6 [1,2,0,0,0,0,0,0,0,4] [5] [] t2023 = true := by
  decide +kernel
def t2019 : CertTree := (.branch false t7143 [(2,t7144),(3,t7145),(4,t7146),(6,t7147),(7,t7148),(9,t7149)])
theorem t2019_ok : checkTreeNode 11 72 6 [1,2,0,0,0,5,0,0,4,0] [] [] t2019 = true := by
  dsimp only [t2019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7143_ok,t7144_ok,t7145_ok,t7146_ok,t7147_ok,t7148_ok,t7149_ok]
  decide +kernel
end Pure11L72
