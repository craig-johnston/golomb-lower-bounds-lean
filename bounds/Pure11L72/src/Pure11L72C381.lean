import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229827 : CertTree := (.conflictDup 3 5 7 10)
theorem t229827_ok : checkTreeNode 11 72 18 [1,2,10,17,4,5,11,7,8,6] [] [] t229827 = true := by
  decide +kernel
def t229826 : CertTree := (.dual 1 [] [])
theorem t229826_ok : checkTreeNode 11 72 18 [1,2,10,0,4,5,11,7,8,6] [17] [] t229826 = true := by
  decide +kernel
def t228455 : CertTree := (.branch false t229826 [(3,t229827)])
theorem t228455_ok : checkTreeNode 11 72 17 [1,2,10,0,4,5,11,7,8,6] [] [] t228455 = true := by
  dsimp only [t228455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229826_ok,t229827_ok]
  decide +kernel
def t225805 : CertTree := (.advance 5 7 t228455)
theorem t225805_ok : checkTreeNode 11 72 16 [1,2,10,0,4,5,11,7,8,6] [] [] t225805 = true := by
  dsimp only [t225805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228455_ok]
  decide +kernel
def t220301 : CertTree := (.conflictDup 1 4 7 10)
theorem t220301_ok : checkTreeNode 11 72 15 [1,2,14,8,4,5,10,11,7,6] [] [] t220301 = true := by
  decide +kernel
def t220300 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220300_ok : checkTreeNode 11 72 15 [1,2,0,8,4,5,10,11,7,6] [14] [] t220300 = true := by
  decide +kernel
def t220299 : CertTree := (.advance 7 9 t225805)
theorem t220299_ok : checkTreeNode 11 72 15 [1,2,10,0,4,5,11,7,8,6] [] [] t220299 = true := by
  dsimp only [t220299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225805_ok]
  decide +kernel
def t207619 : CertTree := (.branch false t220300 [(2,t220301)])
theorem t207619_ok : checkTreeNode 11 72 14 [1,2,0,8,4,5,10,11,7,6] [] [] t207619 = true := by
  dsimp only [t207619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220300_ok,t220301_ok]
  decide +kernel
def t207618 : CertTree := (.advance 8 10 t220299)
theorem t207618_ok : checkTreeNode 11 72 14 [1,2,10,0,4,5,11,7,8,6] [] [] t207618 = true := by
  dsimp only [t207618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220299_ok]
  decide +kernel
def t207617 : CertTree := (.conflictDup 2 4 7 10)
theorem t207617_ok : checkTreeNode 11 72 14 [1,2,13,11,4,5,7,10,8,6] [] [] t207617 = true := by
  decide +kernel
def t207616 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207616_ok : checkTreeNode 11 72 14 [1,2,0,11,4,5,7,10,8,6] [13] [] t207616 = true := by
  decide +kernel
def t207615 : CertTree := (.conflictDup 2 5 7 10)
theorem t207615_ok : checkTreeNode 11 72 14 [1,2,13,7,4,5,12,10,8,6] [] [] t207615 = true := by
  decide +kernel
def t207614 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207614_ok : checkTreeNode 11 72 14 [1,2,0,7,4,5,12,10,8,6] [13] [] t207614 = true := by
  decide +kernel
def t183265 : CertTree := (.advance 8 10 t207619)
theorem t183265_ok : checkTreeNode 11 72 13 [1,2,0,8,4,5,10,11,7,6] [] [] t183265 = true := by
  dsimp only [t183265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207619_ok]
  decide +kernel
def t183264 : CertTree := (.advance 0 3 t207618)
theorem t183264_ok : checkTreeNode 11 72 13 [1,2,10,0,4,5,11,7,8,6] [] [] t183264 = true := by
  dsimp only [t183264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207618_ok]
  decide +kernel
def t183263 : CertTree := (.branch false t207616 [(2,t207617)])
theorem t183263_ok : checkTreeNode 11 72 13 [1,2,0,11,4,5,7,10,8,6] [] [] t183263 = true := by
  dsimp only [t183263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207616_ok,t207617_ok]
  decide +kernel
def t183262 : CertTree := (.branch false t207614 [(2,t207615)])
theorem t183262_ok : checkTreeNode 11 72 13 [1,2,0,7,4,5,12,10,8,6] [] [] t183262 = true := by
  dsimp only [t183262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207614_ok,t207615_ok]
  decide +kernel
def t183261 : CertTree := (.conflictDup 1 3 8 10)
theorem t183261_ok : checkTreeNode 11 72 13 [1,2,12,7,4,5,0,10,8,6] [] [] t183261 = true := by
  decide +kernel
def t183260 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183260_ok : checkTreeNode 11 72 13 [1,2,0,7,4,5,0,10,8,6] [12] [] t183260 = true := by
  decide +kernel
def t183259 : CertTree := (.conflictDup 3 7 7 10)
theorem t183259_ok : checkTreeNode 11 72 13 [1,2,0,7,4,5,10,12,8,6] [] [] t183259 = true := by
  decide +kernel
def t183258 : CertTree := (.conflictDup 1 3 8 10)
theorem t183258_ok : checkTreeNode 11 72 13 [1,2,12,7,4,5,10,0,8,6] [] [] t183258 = true := by
  decide +kernel
def t183257 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183257_ok : checkTreeNode 11 72 13 [1,2,0,7,4,5,10,0,8,6] [12] [] t183257 = true := by
  decide +kernel
def t183256 : CertTree := (.conflictDup 0 3 8 10)
theorem t183256_ok : checkTreeNode 11 72 13 [1,2,12,10,4,5,11,6,7,8] [] [] t183256 = true := by
  decide +kernel
def t183255 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183255_ok : checkTreeNode 11 72 13 [1,2,0,10,4,5,11,6,7,8] [12] [] t183255 = true := by
  decide +kernel
def t150599 : CertTree := (.conflictDup 3 6 6 8)
theorem t150599_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,11,8,7,6] [] [] t150599 = true := by
  decide +kernel
def t150598 : CertTree := (.conflictDup 1 3 8 10)
theorem t150598_ok : checkTreeNode 11 72 12 [1,2,11,10,4,5,0,8,7,6] [] [] t150598 = true := by
  decide +kernel
def t150597 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t150597_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,0,8,7,6] [11] [] t150597 = true := by
  decide +kernel
def t150596 : CertTree := (.advance 3 5 t183265)
theorem t150596_ok : checkTreeNode 11 72 12 [1,2,0,8,4,5,10,11,7,6] [] [] t150596 = true := by
  dsimp only [t150596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183265_ok]
  decide +kernel
def t150595 : CertTree := (.conflictDup 1 3 8 10)
theorem t150595_ok : checkTreeNode 11 72 12 [1,2,11,8,4,5,10,0,7,6] [] [] t150595 = true := by
  decide +kernel
def t150594 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150594_ok : checkTreeNode 11 72 12 [1,2,0,8,4,5,10,0,7,6] [11] [] t150594 = true := by
  decide +kernel
def t150593 : CertTree := (.advance 1 3 t183264)
theorem t150593_ok : checkTreeNode 11 72 12 [1,2,10,0,4,5,11,7,8,6] [] [] t150593 = true := by
  dsimp only [t150593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183264_ok]
  decide +kernel
def t150592 : CertTree := (.conflictDup 2 4 7 10)
theorem t150592_ok : checkTreeNode 11 72 12 [1,2,10,11,4,5,0,7,8,6] [] [] t150592 = true := by
  decide +kernel
def t150591 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t150591_ok : checkTreeNode 11 72 12 [1,2,10,0,4,5,0,7,8,6] [11] [] t150591 = true := by
  decide +kernel
def t150590 : CertTree := (.conflictDup 4 7 8 10)
theorem t150590_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,8,7,11,6] [] [] t150590 = true := by
  decide +kernel
def t150589 : CertTree := (.conflictDup 1 3 5 7)
theorem t150589_ok : checkTreeNode 11 72 12 [1,2,11,10,4,5,8,7,0,6] [] [] t150589 = true := by
  decide +kernel
def t150588 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150588_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,8,7,0,6] [11] [] t150588 = true := by
  decide +kernel
def t150587 : CertTree := (.advance 5 7 t183263)
theorem t150587_ok : checkTreeNode 11 72 12 [1,2,0,11,4,5,7,10,8,6] [] [] t150587 = true := by
  dsimp only [t150587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183263_ok]
  decide +kernel
def t150586 : CertTree := (.conflictDup 0 3 8 10)
theorem t150586_ok : checkTreeNode 11 72 12 [1,2,11,0,4,5,7,10,8,6] [] [] t150586 = true := by
  decide +kernel
def t150585 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150585_ok : checkTreeNode 11 72 12 [1,2,0,0,4,5,7,10,8,6] [11] [] t150585 = true := by
  decide +kernel
def t150584 : CertTree := (.conflictDup 3 6 7 9)
theorem t150584_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,7,8,11,6] [] [] t150584 = true := by
  decide +kernel
def t150583 : CertTree := (.conflictDup 0 4 4 8)
theorem t150583_ok : checkTreeNode 11 72 12 [1,2,11,10,4,5,7,8,0,6] [] [] t150583 = true := by
  decide +kernel
def t150582 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150582_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,7,8,0,6] [11] [] t150582 = true := by
  decide +kernel
def t150581 : CertTree := (.branch false t183260 [(2,t183261),(6,t183262)])
theorem t150581_ok : checkTreeNode 11 72 12 [1,2,0,7,4,5,0,10,8,6] [] [] t150581 = true := by
  dsimp only [t150581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183260_ok,t183261_ok,t183262_ok]
  decide +kernel
def t150580 : CertTree := (.branch false t183257 [(2,t183258),(7,t183259)])
theorem t150580_ok : checkTreeNode 11 72 12 [1,2,0,7,4,5,10,0,8,6] [] [] t150580 = true := by
  dsimp only [t150580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183257_ok,t183258_ok,t183259_ok]
  decide +kernel
def t150579 : CertTree := (.conflictDup 3 5 5 7)
theorem t150579_ok : checkTreeNode 11 72 12 [1,2,0,11,4,5,10,8,6,7] [] [] t150579 = true := by
  decide +kernel
def t150578 : CertTree := (.conflictDup 1 3 8 10)
theorem t150578_ok : checkTreeNode 11 72 12 [1,2,11,0,4,5,10,8,6,7] [] [] t150578 = true := by
  decide +kernel
def t150577 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150577_ok : checkTreeNode 11 72 12 [1,2,0,0,4,5,10,8,6,7] [11] [] t150577 = true := by
  decide +kernel
def t150576 : CertTree := (.conflictDup 5 7 7 9)
theorem t150576_ok : checkTreeNode 11 72 12 [1,2,0,8,4,5,11,10,6,7] [] [] t150576 = true := by
  decide +kernel
def t150575 : CertTree := (.conflictDup 1 3 8 10)
theorem t150575_ok : checkTreeNode 11 72 12 [1,2,11,8,4,5,0,10,6,7] [] [] t150575 = true := by
  decide +kernel
def t150574 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150574_ok : checkTreeNode 11 72 12 [1,2,0,8,4,5,0,10,6,7] [11] [] t150574 = true := by
  decide +kernel
def t150573 : CertTree := (.conflictDup 3 6 7 9)
theorem t150573_ok : checkTreeNode 11 72 12 [1,2,0,8,4,5,10,11,6,7] [] [] t150573 = true := by
  decide +kernel
def t150572 : CertTree := (.conflictDup 1 3 8 10)
theorem t150572_ok : checkTreeNode 11 72 12 [1,2,11,8,4,5,10,0,6,7] [] [] t150572 = true := by
  decide +kernel
def t150571 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150571_ok : checkTreeNode 11 72 12 [1,2,0,8,4,5,10,0,6,7] [11] [] t150571 = true := by
  decide +kernel
def t150570 : CertTree := (.conflictDup 3 5 5 7)
theorem t150570_ok : checkTreeNode 11 72 12 [1,2,0,11,4,5,10,7,6,8] [] [] t150570 = true := by
  decide +kernel
def t150569 : CertTree := (.conflictDup 0 3 8 10)
theorem t150569_ok : checkTreeNode 11 72 12 [1,2,11,0,4,5,10,7,6,8] [] [] t150569 = true := by
  decide +kernel
def t150568 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150568_ok : checkTreeNode 11 72 12 [1,2,0,0,4,5,10,7,6,8] [11] [] t150568 = true := by
  decide +kernel
def t150567 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t150567_ok : checkTreeNode 11 72 12 [1,2,10,0,4,5,11,6,8,7] [] [] t150567 = true := by
  decide +kernel
def t150566 : CertTree := (.conflictDup 3 5 8 10)
theorem t150566_ok : checkTreeNode 11 72 12 [1,2,10,11,4,5,0,6,8,7] [] [] t150566 = true := by
  decide +kernel
def t150565 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t150565_ok : checkTreeNode 11 72 12 [1,2,10,0,4,5,0,6,8,7] [11] [] t150565 = true := by
  decide +kernel
def t150564 : CertTree := (.branch false t183255 [(2,t183256)])
theorem t150564_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,11,6,7,8] [] [] t150564 = true := by
  dsimp only [t150564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183255_ok,t183256_ok]
  decide +kernel
def t150563 : CertTree := (.conflictDup 2 4 7 10)
theorem t150563_ok : checkTreeNode 11 72 12 [1,2,11,10,4,5,0,6,7,8] [] [] t150563 = true := by
  decide +kernel
def t150562 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150562_ok : checkTreeNode 11 72 12 [1,2,0,10,4,5,0,6,7,8] [11] [] t150562 = true := by
  decide +kernel
def t111738 : CertTree := (.conflictDup 5 7 7 9)
theorem t111738_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,10,8,7,6] [] [] t111738 = true := by
  decide +kernel
def t111737 : CertTree := (.branch false t150597 [(2,t150598),(6,t150599)])
theorem t111737_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,0,8,7,6] [] [] t111737 = true := by
  dsimp only [t111737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150597_ok,t150598_ok,t150599_ok]
  decide +kernel
def t111736 : CertTree := (.conflictDup 0 3 8 10)
theorem t111736_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,0,8,7,6] [] [] t111736 = true := by
  decide +kernel
def t111735 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111735_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,0,8,7,6] [10] [] t111735 = true := by
  decide +kernel
def t111734 : CertTree := (.conflictDup 3 6 7 9)
theorem t111734_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,0,10,7,6] [] [] t111734 = true := by
  decide +kernel
def t111733 : CertTree := (.branch false t150594 [(2,t150595),(7,t150596)])
theorem t111733_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,10,0,7,6] [] [] t111733 = true := by
  dsimp only [t111733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150594_ok,t150595_ok,t150596_ok]
  decide +kernel
def t111732 : CertTree := (.conflictDup 0 3 8 10)
theorem t111732_ok : checkTreeNode 11 72 11 [1,2,10,8,4,5,0,0,7,6] [] [] t111732 = true := by
  decide +kernel
def t111731 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111731_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,0,0,7,6] [10] [] t111731 = true := by
  decide +kernel
def t111730 : CertTree := (.conflictDup 5 7 7 9)
theorem t111730_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,10,7,8,6] [] [] t111730 = true := by
  decide +kernel
def t111729 : CertTree := (.conflictDup 3 5 8 10)
theorem t111729_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,0,7,8,6] [] [] t111729 = true := by
  decide +kernel
def t111728 : CertTree := (.branch false t150591 [(3,t150592),(6,t150593)])
theorem t111728_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,0,7,8,6] [] [] t111728 = true := by
  dsimp only [t111728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150591_ok,t150592_ok,t150593_ok]
  decide +kernel
def t111727 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111727_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,0,7,8,6] [10] [] t111727 = true := by
  decide +kernel
def t111726 : CertTree := (.conflictDup 4 7 7 9)
theorem t111726_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,8,7,10,6] [] [] t111726 = true := by
  decide +kernel
def t111725 : CertTree := (.branch false t150588 [(2,t150589),(8,t150590)])
theorem t111725_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,8,7,0,6] [] [] t111725 = true := by
  dsimp only [t111725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150588_ok,t150589_ok,t150590_ok]
  decide +kernel
def t111724 : CertTree := (.conflictDup 0 3 5 7)
theorem t111724_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,8,7,0,6] [] [] t111724 = true := by
  decide +kernel
def t111723 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t111723_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,8,7,0,6] [10] [] t111723 = true := by
  decide +kernel
def t111722 : CertTree := (.conflictDup 3 6 7 9)
theorem t111722_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,0,7,10,6] [] [] t111722 = true := by
  decide +kernel
def t111721 : CertTree := (.conflictDup 3 6 6 8)
theorem t111721_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,10,7,0,6] [] [] t111721 = true := by
  decide +kernel
def t111720 : CertTree := (.conflictDup 1 3 3 5)
theorem t111720_ok : checkTreeNode 11 72 11 [1,2,10,8,4,5,0,7,0,6] [] [] t111720 = true := by
  decide +kernel
def t111719 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t111719_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,0,7,0,6] [10] [] t111719 = true := by
  decide +kernel
def t111718 : CertTree := (.branch false t150585 [(2,t150586),(3,t150587)])
theorem t111718_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,7,10,8,6] [] [] t111718 = true := by
  dsimp only [t111718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150585_ok,t150586_ok,t150587_ok]
  decide +kernel
def t111717 : CertTree := (.conflictDup 3 5 8 10)
theorem t111717_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,7,0,8,6] [] [] t111717 = true := by
  decide +kernel
def t111716 : CertTree := (.conflictDup 1 3 5 7)
theorem t111716_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,7,0,8,6] [] [] t111716 = true := by
  decide +kernel
def t111715 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t111715_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,7,0,8,6] [10] [] t111715 = true := by
  decide +kernel
def t111714 : CertTree := (.conflictDup 4 7 8 10)
theorem t111714_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,7,8,10,6] [] [] t111714 = true := by
  decide +kernel
def t111713 : CertTree := (.branch false t150582 [(2,t150583),(8,t150584)])
theorem t111713_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,7,8,0,6] [] [] t111713 = true := by
  dsimp only [t111713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150582_ok,t150583_ok,t150584_ok]
  decide +kernel
def t111712 : CertTree := (.conflictDup 1 3 5 7)
theorem t111712_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,7,8,0,6] [] [] t111712 = true := by
  decide +kernel
def t111711 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t111711_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,7,8,0,6] [10] [] t111711 = true := by
  decide +kernel
def t111710 : CertTree := (.advance 3 5 t150581)
theorem t111710_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,0,10,8,6] [] [] t111710 = true := by
  dsimp only [t111710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150581_ok]
  decide +kernel
def t111709 : CertTree := (.advance 3 5 t150580)
theorem t111709_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,10,0,8,6] [] [] t111709 = true := by
  dsimp only [t111709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150580_ok]
  decide +kernel
def t111708 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t111708_ok : checkTreeNode 11 72 11 [1,2,10,7,4,5,0,0,8,6] [] [] t111708 = true := by
  decide +kernel
def t111707 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111707_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,0,0,8,6] [10] [] t111707 = true := by
  decide +kernel
def t111706 : CertTree := (.conflictDup 3 6 8 10)
theorem t111706_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,0,8,10,6] [] [] t111706 = true := by
  decide +kernel
def t111705 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e34618830c2),(5000,p 0x4a52)] [])
theorem t111705_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,10,8,0,6] [] [] t111705 = true := by
  decide +kernel
def t111704 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t111704_ok : checkTreeNode 11 72 11 [1,2,10,7,4,5,0,8,0,6] [] [] t111704 = true := by
  decide +kernel
def t111703 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t111703_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,0,8,0,6] [10] [] t111703 = true := by
  decide +kernel
def t111702 : CertTree := (.branch false t150577 [(2,t150578),(3,t150579)])
theorem t111702_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,10,8,6,7] [] [] t111702 = true := by
  dsimp only [t111702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150577_ok,t150578_ok,t150579_ok]
  decide +kernel
def t111701 : CertTree := (.conflictDup 3 5 7 9)
theorem t111701_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,0,8,6,7] [] [] t111701 = true := by
  decide +kernel
def t111700 : CertTree := (.conflictDup 0 3 8 10)
theorem t111700_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,0,8,6,7] [] [] t111700 = true := by
  decide +kernel
def t111699 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111699_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,0,8,6,7] [10] [] t111699 = true := by
  decide +kernel
def t111698 : CertTree := (.branch false t150574 [(2,t150575),(6,t150576)])
theorem t111698_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,0,10,6,7] [] [] t111698 = true := by
  dsimp only [t111698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150574_ok,t150575_ok,t150576_ok]
  decide +kernel
def t111697 : CertTree := (.branch false t150571 [(2,t150572),(7,t150573)])
theorem t111697_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,10,0,6,7] [] [] t111697 = true := by
  dsimp only [t111697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150571_ok,t150572_ok,t150573_ok]
  decide +kernel
def t111696 : CertTree := (.conflictDup 0 3 8 10)
theorem t111696_ok : checkTreeNode 11 72 11 [1,2,10,8,4,5,0,0,6,7] [] [] t111696 = true := by
  decide +kernel
def t111695 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111695_ok : checkTreeNode 11 72 11 [1,2,0,8,4,5,0,0,6,7] [10] [] t111695 = true := by
  decide +kernel
def t111694 : CertTree := (.branch false t150568 [(2,t150569),(3,t150570)])
theorem t111694_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,10,7,6,8] [] [] t111694 = true := by
  dsimp only [t111694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150568_ok,t150569_ok,t150570_ok]
  decide +kernel
def t111693 : CertTree := (.conflictDup 3 5 8 10)
theorem t111693_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,0,7,6,8] [] [] t111693 = true := by
  decide +kernel
def t111692 : CertTree := (.conflictDup 0 3 7 9)
theorem t111692_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,0,7,6,8] [] [] t111692 = true := by
  decide +kernel
def t111691 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111691_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,0,7,6,8] [10] [] t111691 = true := by
  decide +kernel
def t111690 : CertTree := (.conflictDup 4 7 7 9)
theorem t111690_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,7,10,6,8] [] [] t111690 = true := by
  decide +kernel
def t111689 : CertTree := (.conflictDup 3 5 8 10)
theorem t111689_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,7,0,6,8] [] [] t111689 = true := by
  decide +kernel
def t111688 : CertTree := (.conflictDup 1 3 5 7)
theorem t111688_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,7,0,6,8] [] [] t111688 = true := by
  decide +kernel
def t111687 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t111687_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,7,0,6,8] [10] [] t111687 = true := by
  decide +kernel
def t111686 : CertTree := (.conflictDup 3 6 7 9)
theorem t111686_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,0,10,6,8] [] [] t111686 = true := by
  decide +kernel
def t111685 : CertTree := (.dual 12 [(1,p 0x152907128309414420834618830c2)] [])
theorem t111685_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,10,0,6,8] [] [] t111685 = true := by
  decide +kernel
def t111684 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t111684_ok : checkTreeNode 11 72 11 [1,2,10,7,4,5,0,0,6,8] [] [] t111684 = true := by
  decide +kernel
def t111683 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111683_ok : checkTreeNode 11 72 11 [1,2,0,7,4,5,0,0,6,8] [10] [] t111683 = true := by
  decide +kernel
def t111682 : CertTree := (.conflictDup 5 7 8 10)
theorem t111682_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,10,6,8,7] [] [] t111682 = true := by
  decide +kernel
def t111681 : CertTree := (.conflictDup 3 5 7 9)
theorem t111681_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,0,6,8,7] [] [] t111681 = true := by
  decide +kernel
def t111680 : CertTree := (.branch false t150565 [(3,t150566),(6,t150567)])
theorem t111680_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,0,6,8,7] [] [] t111680 = true := by
  dsimp only [t111680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150565_ok,t150566_ok,t150567_ok]
  decide +kernel
def t111679 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111679_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,0,6,8,7] [10] [] t111679 = true := by
  decide +kernel
def t111678 : CertTree := (.conflictDup 4 7 8 10)
theorem t111678_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,8,6,10,7] [] [] t111678 = true := by
  decide +kernel
def t111677 : CertTree := (.conflictDup 3 5 6 8)
theorem t111677_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,8,6,0,7] [] [] t111677 = true := by
  decide +kernel
def t111676 : CertTree := (.conflictDup 0 3 5 7)
theorem t111676_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,8,6,0,7] [] [] t111676 = true := by
  decide +kernel
def t111675 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t111675_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,8,6,0,7] [10] [] t111675 = true := by
  decide +kernel
def t111674 : CertTree := (.conflictDup 5 7 8 10)
theorem t111674_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,10,6,7,8] [] [] t111674 = true := by
  decide +kernel
def t111673 : CertTree := (.branch false t150562 [(2,t150563),(6,t150564)])
theorem t111673_ok : checkTreeNode 11 72 11 [1,2,0,10,4,5,0,6,7,8] [] [] t111673 = true := by
  dsimp only [t111673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150562_ok,t150563_ok,t150564_ok]
  decide +kernel
def t111672 : CertTree := (.conflictDup 0 3 7 9)
theorem t111672_ok : checkTreeNode 11 72 11 [1,2,10,0,4,5,0,6,7,8] [] [] t111672 = true := by
  decide +kernel
def t111671 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111671_ok : checkTreeNode 11 72 11 [1,2,0,0,4,5,0,6,7,8] [10] [] t111671 = true := by
  decide +kernel
def t72054 : CertTree := (.branch false t111735 [(2,t111736),(3,t111737),(6,t111738)])
theorem t72054_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,0,8,7,6] [] [] t72054 = true := by
  dsimp only [t72054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111735_ok,t111736_ok,t111737_ok,t111738_ok]
  decide +kernel
def t72053 : CertTree := (.branch false t111731 [(2,t111732),(6,t111733),(7,t111734)])
theorem t72053_ok : checkTreeNode 11 72 10 [1,2,0,8,4,5,0,0,7,6] [] [] t72053 = true := by
  dsimp only [t72053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111731_ok,t111732_ok,t111733_ok,t111734_ok]
  decide +kernel
def t72052 : CertTree := (.branch false t111727 [(2,t111728),(3,t111729),(6,t111730)])
theorem t72052_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,0,7,8,6] [] [] t72052 = true := by
  dsimp only [t72052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111727_ok,t111728_ok,t111729_ok,t111730_ok]
  decide +kernel
def t72051 : CertTree := (.branch false t111723 [(2,t111724),(3,t111725),(8,t111726)])
theorem t72051_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,8,7,0,6] [] [] t72051 = true := by
  dsimp only [t72051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111723_ok,t111724_ok,t111725_ok,t111726_ok]
  decide +kernel
def t72050 : CertTree := (.branch false t111719 [(2,t111720),(6,t111721),(8,t111722)])
theorem t72050_ok : checkTreeNode 11 72 10 [1,2,0,8,4,5,0,7,0,6] [] [] t72050 = true := by
  dsimp only [t72050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111719_ok,t111720_ok,t111721_ok,t111722_ok]
  decide +kernel
def t72049 : CertTree := (.branch false t111715 [(2,t111716),(3,t111717),(7,t111718)])
theorem t72049_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,7,0,8,6] [] [] t72049 = true := by
  dsimp only [t72049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111715_ok,t111716_ok,t111717_ok,t111718_ok]
  decide +kernel
def t72048 : CertTree := (.branch false t111711 [(2,t111712),(3,t111713),(8,t111714)])
theorem t72048_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,7,8,0,6] [] [] t72048 = true := by
  dsimp only [t72048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111711_ok,t111712_ok,t111713_ok,t111714_ok]
  decide +kernel
def t72047 : CertTree := (.branch false t111707 [(2,t111708),(6,t111709),(7,t111710)])
theorem t72047_ok : checkTreeNode 11 72 10 [1,2,0,7,4,5,0,0,8,6] [] [] t72047 = true := by
  dsimp only [t72047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111707_ok,t111708_ok,t111709_ok,t111710_ok]
  decide +kernel
def t72046 : CertTree := (.branch false t111703 [(2,t111704),(6,t111705),(8,t111706)])
theorem t72046_ok : checkTreeNode 11 72 10 [1,2,0,7,4,5,0,8,0,6] [] [] t72046 = true := by
  dsimp only [t72046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111703_ok,t111704_ok,t111705_ok,t111706_ok]
  decide +kernel
def t72045 : CertTree := (.branch false t111699 [(2,t111700),(3,t111701),(6,t111702)])
theorem t72045_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,0,8,6,7] [] [] t72045 = true := by
  dsimp only [t72045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111699_ok,t111700_ok,t111701_ok,t111702_ok]
  decide +kernel
def t72044 : CertTree := (.branch false t111695 [(2,t111696),(6,t111697),(7,t111698)])
theorem t72044_ok : checkTreeNode 11 72 10 [1,2,0,8,4,5,0,0,6,7] [] [] t72044 = true := by
  dsimp only [t72044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111695_ok,t111696_ok,t111697_ok,t111698_ok]
  decide +kernel
def t72043 : CertTree := (.branch false t111691 [(2,t111692),(3,t111693),(6,t111694)])
theorem t72043_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,0,7,6,8] [] [] t72043 = true := by
  dsimp only [t72043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111691_ok,t111692_ok,t111693_ok,t111694_ok]
  decide +kernel
def t72042 : CertTree := (.branch false t111687 [(2,t111688),(3,t111689),(7,t111690)])
theorem t72042_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,7,0,6,8] [] [] t72042 = true := by
  dsimp only [t72042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111687_ok,t111688_ok,t111689_ok,t111690_ok]
  decide +kernel
def t72041 : CertTree := (.branch false t111683 [(2,t111684),(6,t111685),(7,t111686)])
theorem t72041_ok : checkTreeNode 11 72 10 [1,2,0,7,4,5,0,0,6,8] [] [] t72041 = true := by
  dsimp only [t72041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111683_ok,t111684_ok,t111685_ok,t111686_ok]
  decide +kernel
def t72040 : CertTree := (.branch false t111679 [(2,t111680),(3,t111681),(6,t111682)])
theorem t72040_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,0,6,8,7] [] [] t72040 = true := by
  dsimp only [t72040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111679_ok,t111680_ok,t111681_ok,t111682_ok]
  decide +kernel
def t72039 : CertTree := (.branch false t111675 [(2,t111676),(3,t111677),(8,t111678)])
theorem t72039_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,8,6,0,7] [] [] t72039 = true := by
  dsimp only [t72039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111675_ok,t111676_ok,t111677_ok,t111678_ok]
  decide +kernel
def t72038 : CertTree := (.branch false t111671 [(2,t111672),(3,t111673),(6,t111674)])
theorem t72038_ok : checkTreeNode 11 72 10 [1,2,0,0,4,5,0,6,7,8] [] [] t72038 = true := by
  dsimp only [t72038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111671_ok,t111672_ok,t111673_ok,t111674_ok]
  decide +kernel
def t39903 : CertTree := (.advance 4 6 t72054)
theorem t39903_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,8,7,6] [] [] t39903 = true := by
  dsimp only [t39903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72054_ok]
  decide +kernel
def t39902 : CertTree := (.conflictDup 5 7 8 10)
theorem t39902_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,8,0,7,6] [] [] t39902 = true := by
  decide +kernel
def t39901 : CertTree := (.advance 4 6 t72053)
theorem t39901_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,0,0,7,6] [] [] t39901 = true := by
  dsimp only [t39901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72053_ok]
  decide +kernel
def t39900 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t39900_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,0,0,7,6] [] [] t39900 = true := by
  decide +kernel
def t39899 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t39899_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,0,7,6] [8] [] t39899 = true := by
  decide +kernel
def t39898 : CertTree := (.advance 4 6 t72052)
theorem t39898_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,7,8,6] [] [] t39898 = true := by
  dsimp only [t39898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72052_ok]
  decide +kernel
def t39897 : CertTree := (.advance 4 6 t72051)
theorem t39897_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,8,7,0,6] [] [] t39897 = true := by
  dsimp only [t39897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72051_ok]
  decide +kernel
def t39896 : CertTree := (.advance 4 6 t72050)
theorem t39896_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,0,7,0,6] [] [] t39896 = true := by
  dsimp only [t39896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72050_ok]
  decide +kernel
def t39895 : CertTree := (.dual 9999 [(714,p 0x54a4a0990730839468c41862083102),(1429,p 0x12948739c2108),(3571,p 0x94a439ce),(1429,p 0x4a52)] [])
theorem t39895_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,0,7,0,6] [] [] t39895 = true := by
  decide +kernel
def t39894 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t39894_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,7,0,6] [8] [] t39894 = true := by
  decide +kernel
def t39893 : CertTree := (.advance 4 6 t72049)
theorem t39893_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,7,0,8,6] [] [] t39893 = true := by
  dsimp only [t39893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72049_ok]
  decide +kernel
def t39892 : CertTree := (.advance 4 6 t72048)
theorem t39892_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,7,8,0,6] [] [] t39892 = true := by
  dsimp only [t39892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72048_ok]
  decide +kernel
def t39891 : CertTree := (.conflictDup 3 5 5 7)
theorem t39891_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,7,0,0,6] [] [] t39891 = true := by
  decide +kernel
def t39890 : CertTree := (.dual 9999 [(833,p 0x555250710830841468c41862083102),(1667,p 0x2a4210),(2500,p 0x264210)] [])
theorem t39890_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,7,0,0,6] [] [] t39890 = true := by
  decide +kernel
def t39889 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t39889_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,7,0,0,6] [8] [] t39889 = true := by
  decide +kernel
def t39888 : CertTree := (.advance 4 6 t72047)
theorem t39888_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,0,0,8,6] [] [] t39888 = true := by
  dsimp only [t39888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72047_ok]
  decide +kernel
def t39887 : CertTree := (.advance 4 6 t72046)
theorem t39887_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,0,8,0,6] [] [] t39887 = true := by
  dsimp only [t39887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72046_ok]
  decide +kernel
def t39886 : CertTree := (.dual 9998 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210),(2500,p 0x4a52)] [])
theorem t39886_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,8,0,0,6] [] [] t39886 = true := by
  decide +kernel
def t39885 : CertTree := (.conflictDup 0 3 3 5)
theorem t39885_ok : checkTreeNode 11 72 9 [1,2,8,7,4,5,0,0,0,6] [] [] t39885 = true := by
  decide +kernel
def t39884 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t39884_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,0,0,0,6] [8] [] t39884 = true := by
  decide +kernel
def t39883 : CertTree := (.advance 4 6 t72045)
theorem t39883_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,8,6,7] [] [] t39883 = true := by
  dsimp only [t39883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72045_ok]
  decide +kernel
def t39882 : CertTree := (.conflictDup 5 7 8 10)
theorem t39882_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,8,0,6,7] [] [] t39882 = true := by
  decide +kernel
def t39881 : CertTree := (.advance 4 6 t72044)
theorem t39881_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,0,0,6,7] [] [] t39881 = true := by
  dsimp only [t39881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72044_ok]
  decide +kernel
def t39880 : CertTree := (.dual 10003 [(667,p 0x2a890730839468c41862082902),(1333,p 0x44739c2908),(4667,p 0x2239ce)] [])
theorem t39880_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,0,0,6,7] [] [] t39880 = true := by
  decide +kernel
def t39879 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t39879_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,0,6,7] [8] [] t39879 = true := by
  decide +kernel
def t39878 : CertTree := (.advance 4 6 t72043)
theorem t39878_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,7,6,8] [] [] t39878 = true := by
  dsimp only [t39878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72043_ok]
  decide +kernel
def t39877 : CertTree := (.conflictDup 5 7 7 9)
theorem t39877_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,8,7,6,0] [] [] t39877 = true := by
  decide +kernel
def t39876 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t39876_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,0,7,6,0] [] [] t39876 = true := by
  decide +kernel
def t39875 : CertTree := (.dual 10000 [(909,p 0xa94a48a520a92730939468c41862082902),(6364,p 0x5294)] [])
theorem t39875_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,0,7,6,0] [] [] t39875 = true := by
  decide +kernel
def t39874 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t39874_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,7,6,0] [8] [] t39874 = true := by
  decide +kernel
def t39873 : CertTree := (.advance 4 6 t72042)
theorem t39873_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,7,0,6,8] [] [] t39873 = true := by
  dsimp only [t39873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72042_ok]
  decide +kernel
def t39872 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t39872_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,7,8,6,0] [] [] t39872 = true := by
  decide +kernel
def t39871 : CertTree := (.conflictDup 3 5 5 7)
theorem t39871_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,7,0,6,0] [] [] t39871 = true := by
  decide +kernel
def t39870 : CertTree := (.dual 9999 [(769,p 0xa94a495290712830941478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t39870_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,7,0,6,0] [] [] t39870 = true := by
  decide +kernel
def t39869 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t39869_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,7,0,6,0] [8] [] t39869 = true := by
  decide +kernel
def t39868 : CertTree := (.advance 4 6 t72041)
theorem t39868_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,0,0,6,8] [] [] t39868 = true := by
  dsimp only [t39868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72041_ok]
  decide +kernel
def t39867 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t39867_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,0,8,6,0] [] [] t39867 = true := by
  decide +kernel
def t39866 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39866_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,8,0,6,0] [] [] t39866 = true := by
  decide +kernel
def t39865 : CertTree := (.conflictDup 0 3 3 5)
theorem t39865_ok : checkTreeNode 11 72 9 [1,2,8,7,4,5,0,0,6,0] [] [] t39865 = true := by
  decide +kernel
def t39864 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t39864_ok : checkTreeNode 11 72 9 [1,2,0,7,4,5,0,0,6,0] [8] [] t39864 = true := by
  decide +kernel
def t39863 : CertTree := (.advance 4 6 t72040)
theorem t39863_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,6,8,7] [] [] t39863 = true := by
  dsimp only [t39863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72040_ok]
  decide +kernel
def t39862 : CertTree := (.advance 4 6 t72039)
theorem t39862_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,8,6,0,7] [] [] t39862 = true := by
  dsimp only [t39862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72039_ok]
  decide +kernel
def t39861 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t39861_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,0,6,0,7] [] [] t39861 = true := by
  decide +kernel
def t39860 : CertTree := (.dual 9999 [(714,p 0x54a4a0990730839468c41862083102),(1429,p 0x12948739c2108),(3571,p 0x94a439ce),(1429,p 0x4a52)] [])
theorem t39860_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,0,6,0,7] [] [] t39860 = true := by
  decide +kernel
def t39859 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t39859_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,6,0,7] [8] [] t39859 = true := by
  decide +kernel
def t39858 : CertTree := (.advance 4 6 t72038)
theorem t39858_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,6,7,8] [] [] t39858 = true := by
  dsimp only [t39858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72038_ok]
  decide +kernel
def t39857 : CertTree := (.conflictDup 5 7 7 9)
theorem t39857_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,8,6,7,0] [] [] t39857 = true := by
  decide +kernel
def t39856 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t39856_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,0,6,7,0] [] [] t39856 = true := by
  decide +kernel
def t39855 : CertTree := (.dual 10000 [(909,p 0xa94a48a520a92730939468c41862082902),(6364,p 0x5294)] [])
theorem t39855_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,0,6,7,0] [] [] t39855 = true := by
  decide +kernel
def t39854 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t39854_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,0,6,7,0] [8] [] t39854 = true := by
  decide +kernel
def t39853 : CertTree := (.conflictDup 4 7 8 10)
theorem t39853_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,6,0,8,7] [] [] t39853 = true := by
  decide +kernel
def t39852 : CertTree := (.dual 9998 [(526,p 0x54a4a0524e29261492913c618830c2),(1053,p 0xa92940b1c318818c2),(1579,p 0x4a52)] [])
theorem t39852_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,6,8,0,7] [] [] t39852 = true := by
  decide +kernel
def t39851 : CertTree := (.dual 12 [(1,p 0x5552907148309414420834618830c2)] [])
theorem t39851_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,6,0,0,7] [] [] t39851 = true := by
  decide +kernel
def t39850 : CertTree := (.conflictDup 0 3 5 7)
theorem t39850_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,6,0,0,7] [] [] t39850 = true := by
  decide +kernel
def t39849 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t39849_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,6,0,0,7] [8] [] t39849 = true := by
  decide +kernel
def t39848 : CertTree := (.conflictDup 4 7 8 10)
theorem t39848_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,6,0,7,8] [] [] t39848 = true := by
  decide +kernel
def t39847 : CertTree := (.conflictDup 4 7 7 9)
theorem t39847_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,6,8,7,0] [] [] t39847 = true := by
  decide +kernel
def t39846 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39846_ok : checkTreeNode 11 72 9 [1,2,0,8,4,5,6,0,7,0] [] [] t39846 = true := by
  decide +kernel
def t39845 : CertTree := (.conflictDup 0 3 5 7)
theorem t39845_ok : checkTreeNode 11 72 9 [1,2,8,0,4,5,6,0,7,0] [] [] t39845 = true := by
  decide +kernel
def t39844 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t39844_ok : checkTreeNode 11 72 9 [1,2,0,0,4,5,6,0,7,0] [8] [] t39844 = true := by
  decide +kernel
def t19211 : CertTree := (.branch false t39899 [(2,t39900),(3,t39901),(6,t39902),(7,t39903)])
theorem t19211_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,0,7,6] [] [] t19211 = true := by
  dsimp only [t19211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39899_ok,t39900_ok,t39901_ok,t39902_ok,t39903_ok]
  decide +kernel
def t19210 : CertTree := (.branch false t39894 [(2,t39895),(3,t39896),(6,t39897),(8,t39898)])
theorem t19210_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,7,0,6] [] [] t19210 = true := by
  dsimp only [t19210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39894_ok,t39895_ok,t39896_ok,t39897_ok,t39898_ok]
  decide +kernel
def t19209 : CertTree := (.branch false t39889 [(2,t39890),(3,t39891),(7,t39892),(8,t39893)])
theorem t19209_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,7,0,0,6] [] [] t19209 = true := by
  dsimp only [t19209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39889_ok,t39890_ok,t39891_ok,t39892_ok,t39893_ok]
  decide +kernel
def t19208 : CertTree := (.branch false t39884 [(2,t39885),(6,t39886),(7,t39887),(8,t39888)])
theorem t19208_ok : checkTreeNode 11 72 8 [1,2,0,7,4,5,0,0,0,6] [] [] t19208 = true := by
  dsimp only [t19208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39884_ok,t39885_ok,t39886_ok,t39887_ok,t39888_ok]
  decide +kernel
def t19207 : CertTree := (.conflictDup 1 3 4 6)
theorem t19207_ok : checkTreeNode 11 72 8 [1,2,7,0,4,5,0,0,0,6] [] [] t19207 = true := by
  decide +kernel
def t19206 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t19206_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,0,0,6] [7] [] t19206 = true := by
  decide +kernel
def t19205 : CertTree := (.branch false t39879 [(2,t39880),(3,t39881),(6,t39882),(7,t39883)])
theorem t19205_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,0,6,7] [] [] t19205 = true := by
  dsimp only [t19205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39879_ok,t39880_ok,t39881_ok,t39882_ok,t39883_ok]
  decide +kernel
def t19204 : CertTree := (.branch false t39874 [(2,t39875),(3,t39876),(6,t39877),(9,t39878)])
theorem t19204_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,7,6,0] [] [] t19204 = true := by
  dsimp only [t19204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39874_ok,t39875_ok,t39876_ok,t39877_ok,t39878_ok]
  decide +kernel
def t19203 : CertTree := (.branch false t39869 [(2,t39870),(3,t39871),(7,t39872),(9,t39873)])
theorem t19203_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,7,0,6,0] [] [] t19203 = true := by
  dsimp only [t19203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39869_ok,t39870_ok,t39871_ok,t39872_ok,t39873_ok]
  decide +kernel
def t19202 : CertTree := (.branch false t39864 [(2,t39865),(6,t39866),(7,t39867),(9,t39868)])
theorem t19202_ok : checkTreeNode 11 72 8 [1,2,0,7,4,5,0,0,6,0] [] [] t19202 = true := by
  dsimp only [t19202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39864_ok,t39865_ok,t39866_ok,t39867_ok,t39868_ok]
  decide +kernel
def t19201 : CertTree := (.conflictDup 1 3 4 6)
theorem t19201_ok : checkTreeNode 11 72 8 [1,2,7,0,4,5,0,0,6,0] [] [] t19201 = true := by
  decide +kernel
def t19200 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t19200_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,0,6,0] [7] [] t19200 = true := by
  decide +kernel
def t19199 : CertTree := (.branch false t39859 [(2,t39860),(3,t39861),(6,t39862),(8,t39863)])
theorem t19199_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,6,0,7] [] [] t19199 = true := by
  dsimp only [t19199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39859_ok,t39860_ok,t39861_ok,t39862_ok,t39863_ok]
  decide +kernel
def t19198 : CertTree := (.branch false t39854 [(2,t39855),(3,t39856),(6,t39857),(9,t39858)])
theorem t19198_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,6,7,0] [] [] t19198 = true := by
  dsimp only [t19198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39854_ok,t39855_ok,t39856_ok,t39857_ok,t39858_ok]
  decide +kernel
def t19197 : CertTree := (.dual 10005 [(556,p 0x1554a4a0524e292614928f34618830c2),(555,p 0x2aa94940d1c318818c2),(556,p 0x2aa94940b1c318818c2),(3333,p 0x5294)] [])
theorem t19197_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,7,6,0,0] [] [] t19197 = true := by
  decide +kernel
def t19196 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19196_ok : checkTreeNode 11 72 8 [1,2,0,7,4,5,0,6,0,0] [] [] t19196 = true := by
  decide +kernel
def t19195 : CertTree := (.conflictDup 1 3 4 6)
theorem t19195_ok : checkTreeNode 11 72 8 [1,2,7,0,4,5,0,6,0,0] [] [] t19195 = true := by
  decide +kernel
def t19194 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t19194_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,0,6,0,0] [7] [] t19194 = true := by
  decide +kernel
def t19193 : CertTree := (.branch false t39849 [(2,t39850),(3,t39851),(7,t39852),(8,t39853)])
theorem t19193_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,6,0,0,7] [] [] t19193 = true := by
  dsimp only [t19193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39849_ok,t39850_ok,t39851_ok,t39852_ok,t39853_ok]
  decide +kernel
def t19192 : CertTree := (.branch false t39844 [(2,t39845),(3,t39846),(7,t39847),(9,t39848)])
theorem t19192_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,6,0,7,0] [] [] t19192 = true := by
  dsimp only [t19192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39844_ok,t39845_ok,t39846_ok,t39847_ok,t39848_ok]
  decide +kernel
def t19191 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t19191_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,6,7,0,0] [] [] t19191 = true := by
  decide +kernel
def t19190 : CertTree := (.conflictDup 3 5 5 7)
theorem t19190_ok : checkTreeNode 11 72 8 [1,2,0,7,4,5,6,0,0,0] [] [] t19190 = true := by
  decide +kernel
def t19189 : CertTree := (.conflictDup 1 3 4 6)
theorem t19189_ok : checkTreeNode 11 72 8 [1,2,7,0,4,5,6,0,0,0] [] [] t19189 = true := by
  decide +kernel
def t19188 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t19188_ok : checkTreeNode 11 72 8 [1,2,0,0,4,5,6,0,0,0] [7] [] t19188 = true := by
  decide +kernel
def t6974 : CertTree := (.branch false t19206 [(2,t19207),(3,t19208),(6,t19209),(7,t19210),(8,t19211)])
theorem t6974_ok : checkTreeNode 11 72 7 [1,2,0,0,4,5,0,0,0,6] [] [] t6974 = true := by
  dsimp only [t6974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19206_ok,t19207_ok,t19208_ok,t19209_ok,t19210_ok,t19211_ok]
  decide +kernel
def t6973 : CertTree := (.branch false t19200 [(2,t19201),(3,t19202),(6,t19203),(7,t19204),(9,t19205)])
theorem t6973_ok : checkTreeNode 11 72 7 [1,2,0,0,4,5,0,0,6,0] [] [] t6973 = true := by
  dsimp only [t6973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19200_ok,t19201_ok,t19202_ok,t19203_ok,t19204_ok,t19205_ok]
  decide +kernel
def t6972 : CertTree := (.branch false t19194 [(2,t19195),(3,t19196),(6,t19197),(8,t19198),(9,t19199)])
theorem t6972_ok : checkTreeNode 11 72 7 [1,2,0,0,4,5,0,6,0,0] [] [] t6972 = true := by
  dsimp only [t6972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19194_ok,t19195_ok,t19196_ok,t19197_ok,t19198_ok,t19199_ok]
  decide +kernel
def t6971 : CertTree := (.branch false t19188 [(2,t19189),(3,t19190),(7,t19191),(8,t19192),(9,t19193)])
theorem t6971_ok : checkTreeNode 11 72 7 [1,2,0,0,4,5,6,0,0,0] [] [] t6971 = true := by
  dsimp only [t6971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19188_ok,t19189_ok,t19190_ok,t19191_ok,t19192_ok,t19193_ok]
  decide +kernel
def t6970 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t6970_ok : checkTreeNode 11 72 7 [1,2,0,6,4,5,0,0,0,0] [] [] t6970 = true := by
  decide +kernel
def t6969 : CertTree := (.conflictDup 0 3 4 6)
theorem t6969_ok : checkTreeNode 11 72 7 [1,2,6,0,4,5,0,0,0,0] [] [] t6969 = true := by
  decide +kernel
def t6968 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t6968_ok : checkTreeNode 11 72 7 [1,2,0,0,4,5,0,0,0,0] [6] [] t6968 = true := by
  decide +kernel
def t1986 : CertTree := (.branch false t6968 [(2,t6969),(3,t6970),(6,t6971),(7,t6972),(8,t6973),(9,t6974)])
theorem t1986_ok : checkTreeNode 11 72 6 [1,2,0,0,4,5,0,0,0,0] [] [] t1986 = true := by
  dsimp only [t1986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6968_ok,t6969_ok,t6970_ok,t6971_ok,t6972_ok,t6973_ok,t6974_ok]
  decide +kernel
end Pure11L72
