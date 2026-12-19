import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228116 : CertTree := (.conflictDup 0 3 7 10)
theorem t228116_ok : checkTreeNode 11 72 16 [2,4,15,1,8,5,12,11,7,3] [] [] t228116 = true := by
  decide +kernel
def t228115 : CertTree := (.dual 13 [(1,p 0x3c618830c2)] [])
theorem t228115_ok : checkTreeNode 11 72 16 [2,4,0,1,8,5,12,11,7,3] [15] [] t228115 = true := by
  decide +kernel
def t228114 : CertTree := (.conflictDup 0 4 7 10)
theorem t228114_ok : checkTreeNode 11 72 16 [2,4,15,1,8,5,11,12,7,3] [] [] t228114 = true := by
  decide +kernel
def t228113 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t228113_ok : checkTreeNode 11 72 16 [2,4,0,1,8,5,11,12,7,3] [15] [] t228113 = true := by
  decide +kernel
def t225082 : CertTree := (.branch false t228115 [(2,t228116)])
theorem t225082_ok : checkTreeNode 11 72 15 [2,4,0,1,8,5,12,11,7,3] [] [] t225082 = true := by
  dsimp only [t225082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228115_ok,t228116_ok]
  decide +kernel
def t225081 : CertTree := (.branch false t228113 [(2,t228114)])
theorem t225081_ok : checkTreeNode 11 72 15 [2,4,0,1,8,5,11,12,7,3] [] [] t225081 = true := by
  dsimp only [t225081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228113_ok,t228114_ok]
  decide +kernel
def t225080 : CertTree := (.conflictDup 0 3 6 9)
theorem t225080_ok : checkTreeNode 11 72 15 [2,11,9,1,0,6,14,5,3,4] [] [] t225080 = true := by
  decide +kernel
def t225079 : CertTree := (.conflictDup 1 3 4 6)
theorem t225079_ok : checkTreeNode 11 72 15 [2,11,9,1,14,6,0,5,3,4] [] [] t225079 = true := by
  decide +kernel
def t225078 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t225078_ok : checkTreeNode 11 72 15 [2,11,9,1,0,6,0,5,3,4] [14] [] t225078 = true := by
  decide +kernel
def t218449 : CertTree := (.conflictDup 5 7 7 10)
theorem t218449_ok : checkTreeNode 11 72 14 [2,4,0,1,9,13,5,7,8,3] [] [] t218449 = true := by
  decide +kernel
def t218448 : CertTree := (.conflictDup 1 4 7 10)
theorem t218448_ok : checkTreeNode 11 72 14 [2,4,13,1,9,0,5,7,8,3] [] [] t218448 = true := by
  decide +kernel
def t218447 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218447_ok : checkTreeNode 11 72 14 [2,4,0,1,9,0,5,7,8,3] [13] [] t218447 = true := by
  decide +kernel
def t218446 : CertTree := (.conflictDup 4 7 7 9)
theorem t218446_ok : checkTreeNode 11 72 14 [2,4,0,1,9,7,5,13,8,3] [] [] t218446 = true := by
  decide +kernel
def t218445 : CertTree := (.conflictDup 1 3 3 6)
theorem t218445_ok : checkTreeNode 11 72 14 [2,4,13,1,9,7,5,0,8,3] [] [] t218445 = true := by
  decide +kernel
def t218444 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t218444_ok : checkTreeNode 11 72 14 [2,4,0,1,9,7,5,0,8,3] [13] [] t218444 = true := by
  decide +kernel
def t218443 : CertTree := (.advance 3 6 t225082)
theorem t218443_ok : checkTreeNode 11 72 14 [2,4,0,1,8,5,12,11,7,3] [] [] t218443 = true := by
  dsimp only [t218443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225082_ok]
  decide +kernel
def t218442 : CertTree := (.advance 3 6 t225081)
theorem t218442_ok : checkTreeNode 11 72 14 [2,4,0,1,8,5,11,12,7,3] [] [] t218442 = true := by
  dsimp only [t218442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225081_ok]
  decide +kernel
def t218441 : CertTree := (.conflictDup 4 7 7 9)
theorem t218441_ok : checkTreeNode 11 72 14 [2,4,0,1,9,5,7,13,8,3] [] [] t218441 = true := by
  decide +kernel
def t218440 : CertTree := (.conflictDup 2 4 4 6)
theorem t218440_ok : checkTreeNode 11 72 14 [2,4,13,1,9,5,7,0,8,3] [] [] t218440 = true := by
  decide +kernel
def t218439 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t218439_ok : checkTreeNode 11 72 14 [2,4,0,1,9,5,7,0,8,3] [13] [] t218439 = true := by
  decide +kernel
def t218438 : CertTree := (.branch false t225078 [(4,t225079),(6,t225080)])
theorem t218438_ok : checkTreeNode 11 72 14 [2,11,9,1,0,6,0,5,3,4] [] [] t218438 = true := by
  dsimp only [t218438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225078_ok,t225079_ok,t225080_ok]
  decide +kernel
def t218437 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t218437_ok : checkTreeNode 11 72 14 [2,9,0,1,13,6,10,5,3,4] [] [] t218437 = true := by
  decide +kernel
def t218436 : CertTree := (.conflictDup 1 3 6 10)
theorem t218436_ok : checkTreeNode 11 72 14 [2,9,13,1,0,6,10,5,3,4] [] [] t218436 = true := by
  decide +kernel
def t218435 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t218435_ok : checkTreeNode 11 72 14 [2,9,0,1,0,6,10,5,3,4] [13] [] t218435 = true := by
  decide +kernel
def t204276 : CertTree := (.conflictDup 3 6 7 10)
theorem t204276_ok : checkTreeNode 11 72 13 [2,4,0,1,8,12,5,11,7,3] [] [] t204276 = true := by
  decide +kernel
def t204275 : CertTree := (.conflictDup 2 5 7 10)
theorem t204275_ok : checkTreeNode 11 72 13 [2,4,12,1,8,0,5,11,7,3] [] [] t204275 = true := by
  decide +kernel
def t204274 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204274_ok : checkTreeNode 11 72 13 [2,4,0,1,8,0,5,11,7,3] [12] [] t204274 = true := by
  decide +kernel
def t204273 : CertTree := (.conflictDup 4 6 7 9)
theorem t204273_ok : checkTreeNode 11 72 13 [2,4,0,1,8,11,5,12,7,3] [] [] t204273 = true := by
  decide +kernel
def t204272 : CertTree := (.conflictDup 1 3 5 7)
theorem t204272_ok : checkTreeNode 11 72 13 [2,4,12,1,8,11,5,0,7,3] [] [] t204272 = true := by
  decide +kernel
def t204271 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t204271_ok : checkTreeNode 11 72 13 [2,4,0,1,8,11,5,0,7,3] [12] [] t204271 = true := by
  decide +kernel
def t204270 : CertTree := (.branch false t218447 [(2,t218448),(5,t218449)])
theorem t204270_ok : checkTreeNode 11 72 13 [2,4,0,1,9,0,5,7,8,3] [] [] t204270 = true := by
  dsimp only [t204270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218447_ok,t218448_ok,t218449_ok]
  decide +kernel
def t204269 : CertTree := (.branch false t218444 [(2,t218445),(7,t218446)])
theorem t204269_ok : checkTreeNode 11 72 13 [2,4,0,1,9,7,5,0,8,3] [] [] t204269 = true := by
  dsimp only [t204269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218444_ok,t218445_ok,t218446_ok]
  decide +kernel
def t204268 : CertTree := (.advance 4 6 t218443)
theorem t204268_ok : checkTreeNode 11 72 13 [2,4,0,1,8,5,12,11,7,3] [] [] t204268 = true := by
  dsimp only [t204268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218443_ok]
  decide +kernel
def t204267 : CertTree := (.conflictDup 2 5 7 10)
theorem t204267_ok : checkTreeNode 11 72 13 [2,4,12,1,8,5,0,11,7,3] [] [] t204267 = true := by
  decide +kernel
def t204266 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204266_ok : checkTreeNode 11 72 13 [2,4,0,1,8,5,0,11,7,3] [12] [] t204266 = true := by
  decide +kernel
def t204265 : CertTree := (.advance 4 6 t218442)
theorem t204265_ok : checkTreeNode 11 72 13 [2,4,0,1,8,5,11,12,7,3] [] [] t204265 = true := by
  dsimp only [t204265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218442_ok]
  decide +kernel
def t204264 : CertTree := (.conflictDup 1 3 5 7)
theorem t204264_ok : checkTreeNode 11 72 13 [2,4,12,1,8,5,11,0,7,3] [] [] t204264 = true := by
  decide +kernel
def t204263 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204263_ok : checkTreeNode 11 72 13 [2,4,0,1,8,5,11,0,7,3] [12] [] t204263 = true := by
  decide +kernel
def t204262 : CertTree := (.branch false t218439 [(2,t218440),(7,t218441)])
theorem t204262_ok : checkTreeNode 11 72 13 [2,4,0,1,9,5,7,0,8,3] [] [] t204262 = true := by
  dsimp only [t204262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218439_ok,t218440_ok,t218441_ok]
  decide +kernel
def t204261 : CertTree := (.advance 0 2 t218438)
theorem t204261_ok : checkTreeNode 11 72 13 [2,11,9,1,0,6,0,5,3,4] [] [] t204261 = true := by
  dsimp only [t204261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218438_ok]
  decide +kernel
def t204260 : CertTree := (.branch false t218435 [(2,t218436),(4,t218437)])
theorem t204260_ok : checkTreeNode 11 72 13 [2,9,0,1,0,6,10,5,3,4] [] [] t204260 = true := by
  dsimp only [t204260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218435_ok,t218436_ok,t218437_ok]
  decide +kernel
def t178744 : CertTree := (.conflictDup 4 6 6 9)
theorem t178744_ok : checkTreeNode 11 72 12 [2,4,0,1,11,9,5,8,7,3] [] [] t178744 = true := by
  decide +kernel
def t178743 : CertTree := (.conflictDup 0 4 7 10)
theorem t178743_ok : checkTreeNode 11 72 12 [2,4,11,1,0,9,5,8,7,3] [] [] t178743 = true := by
  decide +kernel
def t178742 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178742_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,5,8,7,3] [11] [] t178742 = true := by
  decide +kernel
def t178741 : CertTree := (.conflictDup 4 6 7 10)
theorem t178741_ok : checkTreeNode 11 72 12 [2,4,0,1,11,8,5,9,7,3] [] [] t178741 = true := by
  decide +kernel
def t178740 : CertTree := (.conflictDup 1 4 7 9)
theorem t178740_ok : checkTreeNode 11 72 12 [2,4,11,1,0,8,5,9,7,3] [] [] t178740 = true := by
  decide +kernel
def t178739 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178739_ok : checkTreeNode 11 72 12 [2,4,0,1,0,8,5,9,7,3] [11] [] t178739 = true := by
  decide +kernel
def t178738 : CertTree := (.branch false t204274 [(2,t204275),(5,t204276)])
theorem t178738_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,5,11,7,3] [] [] t178738 = true := by
  dsimp only [t178738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204274_ok,t204275_ok,t204276_ok]
  decide +kernel
def t178737 : CertTree := (.branch false t204271 [(2,t204272),(7,t204273)])
theorem t178737_ok : checkTreeNode 11 72 12 [2,4,0,1,8,11,5,0,7,3] [] [] t178737 = true := by
  dsimp only [t178737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204271_ok,t204272_ok,t204273_ok]
  decide +kernel
def t178736 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178736_ok : checkTreeNode 11 72 12 [2,4,11,1,8,0,5,0,7,3] [] [] t178736 = true := by
  decide +kernel
def t178735 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178735_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,5,0,7,3] [11] [] t178735 = true := by
  decide +kernel
def t178734 : CertTree := (.advance 6 8 t204270)
theorem t178734_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,5,7,8,3] [] [] t178734 = true := by
  dsimp only [t178734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204270_ok]
  decide +kernel
def t178733 : CertTree := (.conflictDup 3 6 7 9)
theorem t178733_ok : checkTreeNode 11 72 12 [2,4,0,1,9,8,5,7,11,3] [] [] t178733 = true := by
  decide +kernel
def t178732 : CertTree := (.conflictDup 2 4 6 8)
theorem t178732_ok : checkTreeNode 11 72 12 [2,4,11,1,9,8,5,7,0,3] [] [] t178732 = true := by
  decide +kernel
def t178731 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178731_ok : checkTreeNode 11 72 12 [2,4,0,1,9,8,5,7,0,3] [11] [] t178731 = true := by
  decide +kernel
def t178730 : CertTree := (.conflictDup 3 6 7 10)
theorem t178730_ok : checkTreeNode 11 72 12 [2,4,0,1,8,11,5,7,10,3] [] [] t178730 = true := by
  decide +kernel
def t178729 : CertTree := (.conflictDup 2 5 7 10)
theorem t178729_ok : checkTreeNode 11 72 12 [2,4,11,1,8,0,5,7,10,3] [] [] t178729 = true := by
  decide +kernel
def t178728 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178728_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,5,7,10,3] [11] [] t178728 = true := by
  decide +kernel
def t178727 : CertTree := (.conflictDup 4 6 7 9)
theorem t178727_ok : checkTreeNode 11 72 12 [2,4,0,1,8,10,5,7,11,3] [] [] t178727 = true := by
  decide +kernel
def t178726 : CertTree := (.conflictDup 2 4 6 8)
theorem t178726_ok : checkTreeNode 11 72 12 [2,4,11,1,8,10,5,7,0,3] [] [] t178726 = true := by
  decide +kernel
def t178725 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178725_ok : checkTreeNode 11 72 12 [2,4,0,1,8,10,5,7,0,3] [11] [] t178725 = true := by
  decide +kernel
def t178724 : CertTree := (.advance 5 7 t204269)
theorem t178724_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,5,0,8,3] [] [] t178724 = true := by
  dsimp only [t178724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204269_ok]
  decide +kernel
def t178723 : CertTree := (.conflictDup 3 7 7 10)
theorem t178723_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,5,8,11,3] [] [] t178723 = true := by
  decide +kernel
def t178722 : CertTree := (.conflictDup 2 4 5 7)
theorem t178722_ok : checkTreeNode 11 72 12 [2,4,11,1,9,7,5,8,0,3] [] [] t178722 = true := by
  decide +kernel
def t178721 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178721_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,5,8,0,3] [11] [] t178721 = true := by
  decide +kernel
def t178720 : CertTree := (.conflictDup 3 7 7 9)
theorem t178720_ok : checkTreeNode 11 72 12 [2,4,0,1,8,7,5,11,10,3] [] [] t178720 = true := by
  decide +kernel
def t178719 : CertTree := (.conflictDup 2 4 5 7)
theorem t178719_ok : checkTreeNode 11 72 12 [2,4,11,1,8,7,5,0,10,3] [] [] t178719 = true := by
  decide +kernel
def t178718 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178718_ok : checkTreeNode 11 72 12 [2,4,0,1,8,7,5,0,10,3] [11] [] t178718 = true := by
  decide +kernel
def t178717 : CertTree := (.conflictDup 3 6 7 9)
theorem t178717_ok : checkTreeNode 11 72 12 [2,4,0,1,7,11,5,10,9,3] [] [] t178717 = true := by
  decide +kernel
def t178716 : CertTree := (.conflictDup 2 4 8 10)
theorem t178716_ok : checkTreeNode 11 72 12 [2,4,11,1,7,0,5,10,9,3] [] [] t178716 = true := by
  decide +kernel
def t178715 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178715_ok : checkTreeNode 11 72 12 [2,4,0,1,7,0,5,10,9,3] [11] [] t178715 = true := by
  decide +kernel
def t178714 : CertTree := (.conflictDup 3 7 7 10)
theorem t178714_ok : checkTreeNode 11 72 12 [2,4,0,1,7,10,5,11,9,3] [] [] t178714 = true := by
  decide +kernel
def t178713 : CertTree := (.conflictDup 2 4 8 10)
theorem t178713_ok : checkTreeNode 11 72 12 [2,4,11,1,7,10,5,0,9,3] [] [] t178713 = true := by
  decide +kernel
def t178712 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34618820c2)] [])
theorem t178712_ok : checkTreeNode 11 72 12 [2,4,0,1,7,10,5,0,9,3] [11] [] t178712 = true := by
  decide +kernel
def t178711 : CertTree := (.conflictDup 3 6 7 9)
theorem t178711_ok : checkTreeNode 11 72 12 [2,4,0,1,7,11,5,9,10,3] [] [] t178711 = true := by
  decide +kernel
def t178710 : CertTree := (.conflictDup 2 5 7 9)
theorem t178710_ok : checkTreeNode 11 72 12 [2,4,11,1,7,0,5,9,10,3] [] [] t178710 = true := by
  decide +kernel
def t178709 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178709_ok : checkTreeNode 11 72 12 [2,4,0,1,7,0,5,9,10,3] [11] [] t178709 = true := by
  decide +kernel
def t178708 : CertTree := (.conflictDup 6 8 8 10)
theorem t178708_ok : checkTreeNode 11 72 12 [2,4,0,1,7,10,5,9,11,3] [] [] t178708 = true := by
  decide +kernel
def t178707 : CertTree := (.conflictDup 1 3 5 7)
theorem t178707_ok : checkTreeNode 11 72 12 [2,4,11,1,7,10,5,9,0,3] [] [] t178707 = true := by
  decide +kernel
def t178706 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178706_ok : checkTreeNode 11 72 12 [2,4,0,1,7,10,5,9,0,3] [11] [] t178706 = true := by
  decide +kernel
def t178705 : CertTree := (.conflictDup 4 7 7 9)
theorem t178705_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,5,11,10,3] [] [] t178705 = true := by
  decide +kernel
def t178704 : CertTree := (.conflictDup 1 4 4 6)
theorem t178704_ok : checkTreeNode 11 72 12 [2,4,11,1,7,9,5,0,10,3] [] [] t178704 = true := by
  decide +kernel
def t178703 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178703_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,5,0,10,3] [11] [] t178703 = true := by
  decide +kernel
def t178702 : CertTree := (.conflictDup 5 7 8 10)
theorem t178702_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,5,10,11,3] [] [] t178702 = true := by
  decide +kernel
def t178701 : CertTree := (.conflictDup 1 3 6 8)
theorem t178701_ok : checkTreeNode 11 72 12 [2,4,11,1,7,9,5,10,0,3] [] [] t178701 = true := by
  decide +kernel
def t178700 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178700_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,5,10,0,3] [11] [] t178700 = true := by
  decide +kernel
def t178699 : CertTree := (.conflictDup 3 6 6 8)
theorem t178699_ok : checkTreeNode 11 72 12 [2,4,0,1,11,5,9,8,7,3] [] [] t178699 = true := by
  decide +kernel
def t178698 : CertTree := (.conflictDup 0 4 7 10)
theorem t178698_ok : checkTreeNode 11 72 12 [2,4,11,1,0,5,9,8,7,3] [] [] t178698 = true := by
  decide +kernel
def t178697 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178697_ok : checkTreeNode 11 72 12 [2,4,0,1,0,5,9,8,7,3] [11] [] t178697 = true := by
  decide +kernel
def t178696 : CertTree := (.conflictDup 4 6 7 9)
theorem t178696_ok : checkTreeNode 11 72 12 [2,4,0,1,11,5,8,9,7,3] [] [] t178696 = true := by
  decide +kernel
def t178695 : CertTree := (.conflictDup 1 4 7 9)
theorem t178695_ok : checkTreeNode 11 72 12 [2,4,11,1,0,5,8,9,7,3] [] [] t178695 = true := by
  decide +kernel
def t178694 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178694_ok : checkTreeNode 11 72 12 [2,4,0,1,0,5,8,9,7,3] [11] [] t178694 = true := by
  decide +kernel
def t178693 : CertTree := (.branch false t204266 [(2,t204267),(6,t204268)])
theorem t178693_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,0,11,7,3] [] [] t178693 = true := by
  dsimp only [t178693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204266_ok,t204267_ok,t204268_ok]
  decide +kernel
def t178692 : CertTree := (.branch false t204263 [(2,t204264),(7,t204265)])
theorem t178692_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,11,0,7,3] [] [] t178692 = true := by
  dsimp only [t178692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204263_ok,t204264_ok,t204265_ok]
  decide +kernel
def t178691 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t178691_ok : checkTreeNode 11 72 12 [2,4,11,1,8,5,0,0,7,3] [] [] t178691 = true := by
  decide +kernel
def t178690 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t178690_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,0,0,7,3] [11] [] t178690 = true := by
  decide +kernel
def t178689 : CertTree := (.conflictDup 3 6 8 10)
theorem t178689_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,10,7,11,3] [] [] t178689 = true := by
  decide +kernel
def t178688 : CertTree := (.conflictDup 0 3 6 8)
theorem t178688_ok : checkTreeNode 11 72 12 [2,4,11,1,8,5,10,7,0,3] [] [] t178688 = true := by
  decide +kernel
def t178687 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178687_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,10,7,0,3] [11] [] t178687 = true := by
  decide +kernel
def t178686 : CertTree := (.advance 5 7 t204262)
theorem t178686_ok : checkTreeNode 11 72 12 [2,4,0,1,9,5,7,0,8,3] [] [] t178686 = true := by
  dsimp only [t178686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204262_ok]
  decide +kernel
def t178685 : CertTree := (.conflictDup 3 6 8 10)
theorem t178685_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,7,10,11,3] [] [] t178685 = true := by
  decide +kernel
def t178684 : CertTree := (.conflictDup 0 3 6 8)
theorem t178684_ok : checkTreeNode 11 72 12 [2,4,11,1,8,5,7,10,0,3] [] [] t178684 = true := by
  decide +kernel
def t178683 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178683_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,7,10,0,3] [11] [] t178683 = true := by
  decide +kernel
def t178682 : CertTree := (.conflictDup 3 7 7 10)
theorem t178682_ok : checkTreeNode 11 72 12 [2,4,0,1,7,5,10,9,11,3] [] [] t178682 = true := by
  decide +kernel
def t178681 : CertTree := (.conflictDup 2 5 6 8)
theorem t178681_ok : checkTreeNode 11 72 12 [2,4,11,1,7,5,10,9,0,3] [] [] t178681 = true := by
  decide +kernel
def t178680 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178680_ok : checkTreeNode 11 72 12 [2,4,0,1,7,5,10,9,0,3] [11] [] t178680 = true := by
  decide +kernel
def t178679 : CertTree := (.conflictDup 5 7 8 10)
theorem t178679_ok : checkTreeNode 11 72 12 [2,4,0,1,7,5,9,10,11,3] [] [] t178679 = true := by
  decide +kernel
def t178678 : CertTree := (.conflictDup 2 5 6 8)
theorem t178678_ok : checkTreeNode 11 72 12 [2,4,11,1,7,5,9,10,0,3] [] [] t178678 = true := by
  decide +kernel
def t178677 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178677_ok : checkTreeNode 11 72 12 [2,4,0,1,7,5,9,10,0,3] [11] [] t178677 = true := by
  decide +kernel
def t178676 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t178676_ok : checkTreeNode 11 72 12 [2,0,9,1,0,6,11,5,3,4] [] [] t178676 = true := by
  decide +kernel
def t178675 : CertTree := (.conflictDup 3 5 7 10)
theorem t178675_ok : checkTreeNode 11 72 12 [2,0,9,1,11,6,0,5,3,4] [] [] t178675 = true := by
  decide +kernel
def t178674 : CertTree := (.advance 7 10 t204261)
theorem t178674_ok : checkTreeNode 11 72 12 [2,11,9,1,0,6,0,5,3,4] [] [] t178674 = true := by
  dsimp only [t178674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204261_ok]
  decide +kernel
def t178673 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t178673_ok : checkTreeNode 11 72 12 [2,0,9,1,0,6,0,5,3,4] [11] [] t178673 = true := by
  decide +kernel
def t178672 : CertTree := (.advance 7 10 t204260)
theorem t178672_ok : checkTreeNode 11 72 12 [2,9,0,1,0,6,10,5,3,4] [] [] t178672 = true := by
  dsimp only [t178672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204260_ok]
  decide +kernel
def t144902 : CertTree := (.branch false t178742 [(2,t178743),(4,t178744)])
theorem t144902_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,5,8,7,3] [] [] t144902 = true := by
  dsimp only [t144902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178742_ok,t178743_ok,t178744_ok]
  decide +kernel
def t144901 : CertTree := (.branch false t178739 [(2,t178740),(4,t178741)])
theorem t144901_ok : checkTreeNode 11 72 11 [2,4,0,1,0,8,5,9,7,3] [] [] t144901 = true := by
  dsimp only [t144901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178739_ok,t178740_ok,t178741_ok]
  decide +kernel
def t144900 : CertTree := (.branch false t178735 [(2,t178736),(5,t178737),(7,t178738)])
theorem t144900_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,5,0,7,3] [] [] t144900 = true := by
  dsimp only [t144900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178735_ok,t178736_ok,t178737_ok,t178738_ok]
  decide +kernel
def t144899 : CertTree := (.conflictDup 3 5 8 10)
theorem t144899_ok : checkTreeNode 11 72 11 [2,4,0,1,10,9,5,7,8,3] [] [] t144899 = true := by
  decide +kernel
def t144898 : CertTree := (.conflictDup 2 4 8 10)
theorem t144898_ok : checkTreeNode 11 72 11 [2,4,10,1,0,9,5,7,8,3] [] [] t144898 = true := by
  decide +kernel
def t144897 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144897_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,5,7,8,3] [10] [] t144897 = true := by
  decide +kernel
def t144896 : CertTree := (.advance 8 10 t178734)
theorem t144896_ok : checkTreeNode 11 72 11 [2,4,0,1,9,0,5,7,8,3] [] [] t144896 = true := by
  dsimp only [t144896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178734_ok]
  decide +kernel
def t144895 : CertTree := (.branch false t178731 [(2,t178732),(8,t178733)])
theorem t144895_ok : checkTreeNode 11 72 11 [2,4,0,1,9,8,5,7,0,3] [] [] t144895 = true := by
  dsimp only [t144895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178731_ok,t178732_ok,t178733_ok]
  decide +kernel
def t144894 : CertTree := (.branch false t178728 [(2,t178729),(5,t178730)])
theorem t144894_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,5,7,10,3] [] [] t144894 = true := by
  dsimp only [t144894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178728_ok,t178729_ok,t178730_ok]
  decide +kernel
def t144893 : CertTree := (.branch false t178725 [(2,t178726),(8,t178727)])
theorem t144893_ok : checkTreeNode 11 72 11 [2,4,0,1,8,10,5,7,0,3] [] [] t144893 = true := by
  dsimp only [t144893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178725_ok,t178726_ok,t178727_ok]
  decide +kernel
def t144892 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t144892_ok : checkTreeNode 11 72 11 [2,4,10,1,8,0,5,7,0,3] [] [] t144892 = true := by
  decide +kernel
def t144891 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144891_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,5,7,0,3] [10] [] t144891 = true := by
  decide +kernel
def t144890 : CertTree := (.conflictDup 3 5 8 10)
theorem t144890_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,5,9,8,3] [] [] t144890 = true := by
  decide +kernel
def t144889 : CertTree := (.conflictDup 2 4 8 10)
theorem t144889_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,5,9,8,3] [] [] t144889 = true := by
  decide +kernel
def t144888 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144888_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,5,9,8,3] [10] [] t144888 = true := by
  decide +kernel
def t144887 : CertTree := (.advance 8 10 t178724)
theorem t144887_ok : checkTreeNode 11 72 11 [2,4,0,1,9,7,5,0,8,3] [] [] t144887 = true := by
  dsimp only [t144887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178724_ok]
  decide +kernel
def t144886 : CertTree := (.branch false t178721 [(2,t178722),(8,t178723)])
theorem t144886_ok : checkTreeNode 11 72 11 [2,4,0,1,9,7,5,8,0,3] [] [] t144886 = true := by
  dsimp only [t144886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178721_ok,t178722_ok,t178723_ok]
  decide +kernel
def t144885 : CertTree := (.branch false t178718 [(2,t178719),(7,t178720)])
theorem t144885_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,5,0,10,3] [] [] t144885 = true := by
  dsimp only [t144885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178718_ok,t178719_ok,t178720_ok]
  decide +kernel
def t144884 : CertTree := (.conflictDup 4 6 6 8)
theorem t144884_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,5,10,0,3] [] [] t144884 = true := by
  decide +kernel
def t144883 : CertTree := (.conflictDup 1 4 4 6)
theorem t144883_ok : checkTreeNode 11 72 11 [2,4,10,1,8,7,5,0,0,3] [] [] t144883 = true := by
  decide +kernel
def t144882 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144882_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,5,0,0,3] [10] [] t144882 = true := by
  decide +kernel
def t144881 : CertTree := (.branch false t178715 [(2,t178716),(5,t178717)])
theorem t144881_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,5,10,9,3] [] [] t144881 = true := by
  dsimp only [t144881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178715_ok,t178716_ok,t178717_ok]
  decide +kernel
def t144880 : CertTree := (.branch false t178712 [(2,t178713),(7,t178714)])
theorem t144880_ok : checkTreeNode 11 72 11 [2,4,0,1,7,10,5,0,9,3] [] [] t144880 = true := by
  dsimp only [t144880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178712_ok,t178713_ok,t178714_ok]
  decide +kernel
def t144879 : CertTree := (.dual 2 [(2,p 0x8420318c)] [])
theorem t144879_ok : checkTreeNode 11 72 11 [2,4,10,1,7,0,5,0,9,3] [] [] t144879 = true := by
  decide +kernel
def t144878 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144878_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,5,0,9,3] [10] [] t144878 = true := by
  decide +kernel
def t144877 : CertTree := (.branch false t178709 [(2,t178710),(5,t178711)])
theorem t144877_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,5,9,10,3] [] [] t144877 = true := by
  dsimp only [t144877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178709_ok,t178710_ok,t178711_ok]
  decide +kernel
def t144876 : CertTree := (.branch false t178706 [(2,t178707),(8,t178708)])
theorem t144876_ok : checkTreeNode 11 72 11 [2,4,0,1,7,10,5,9,0,3] [] [] t144876 = true := by
  dsimp only [t144876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178706_ok,t178707_ok,t178708_ok]
  decide +kernel
def t144875 : CertTree := (.conflictDup 1 3 6 8)
theorem t144875_ok : checkTreeNode 11 72 11 [2,4,10,1,7,0,5,9,0,3] [] [] t144875 = true := by
  decide +kernel
def t144874 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t144874_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,5,9,0,3] [10] [] t144874 = true := by
  decide +kernel
def t144873 : CertTree := (.branch false t178703 [(2,t178704),(7,t178705)])
theorem t144873_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,5,0,10,3] [] [] t144873 = true := by
  dsimp only [t144873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178703_ok,t178704_ok,t178705_ok]
  decide +kernel
def t144872 : CertTree := (.branch false t178700 [(2,t178701),(8,t178702)])
theorem t144872_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,5,10,0,3] [] [] t144872 = true := by
  dsimp only [t144872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178700_ok,t178701_ok,t178702_ok]
  decide +kernel
def t144871 : CertTree := (.conflictDup 1 3 5 7)
theorem t144871_ok : checkTreeNode 11 72 11 [2,4,10,1,7,9,5,0,0,3] [] [] t144871 = true := by
  decide +kernel
def t144870 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144870_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,5,0,0,3] [10] [] t144870 = true := by
  decide +kernel
def t144869 : CertTree := (.branch false t178697 [(2,t178698),(4,t178699)])
theorem t144869_ok : checkTreeNode 11 72 11 [2,4,0,1,0,5,9,8,7,3] [] [] t144869 = true := by
  dsimp only [t144869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178697_ok,t178698_ok,t178699_ok]
  decide +kernel
def t144868 : CertTree := (.branch false t178694 [(2,t178695),(4,t178696)])
theorem t144868_ok : checkTreeNode 11 72 11 [2,4,0,1,0,5,8,9,7,3] [] [] t144868 = true := by
  dsimp only [t144868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178694_ok,t178695_ok,t178696_ok]
  decide +kernel
def t144867 : CertTree := (.branch false t178690 [(2,t178691),(6,t178692),(7,t178693)])
theorem t144867_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,0,0,7,3] [] [] t144867 = true := by
  dsimp only [t144867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178690_ok,t178691_ok,t178692_ok,t178693_ok]
  decide +kernel
def t144866 : CertTree := (.conflictDup 3 5 8 10)
theorem t144866_ok : checkTreeNode 11 72 11 [2,4,0,1,10,5,9,7,8,3] [] [] t144866 = true := by
  decide +kernel
def t144865 : CertTree := (.conflictDup 2 4 8 10)
theorem t144865_ok : checkTreeNode 11 72 11 [2,4,10,1,0,5,9,7,8,3] [] [] t144865 = true := by
  decide +kernel
def t144864 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144864_ok : checkTreeNode 11 72 11 [2,4,0,1,0,5,9,7,8,3] [10] [] t144864 = true := by
  decide +kernel
def t144863 : CertTree := (.conflictDup 3 6 7 9)
theorem t144863_ok : checkTreeNode 11 72 11 [2,4,0,1,10,5,8,7,9,3] [] [] t144863 = true := by
  decide +kernel
def t144862 : CertTree := (.conflictDup 0 3 7 9)
theorem t144862_ok : checkTreeNode 11 72 11 [2,4,10,1,0,5,8,7,9,3] [] [] t144862 = true := by
  decide +kernel
def t144861 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144861_ok : checkTreeNode 11 72 11 [2,4,0,1,0,5,8,7,9,3] [10] [] t144861 = true := by
  decide +kernel
def t144860 : CertTree := (.conflictDup 4 6 8 10)
theorem t144860_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,0,7,10,3] [] [] t144860 = true := by
  decide +kernel
def t144859 : CertTree := (.branch false t178687 [(2,t178688),(8,t178689)])
theorem t144859_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,10,7,0,3] [] [] t144859 = true := by
  dsimp only [t144859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178687_ok,t178688_ok,t178689_ok]
  decide +kernel
def t144858 : CertTree := (.conflictDup 1 3 3 6)
theorem t144858_ok : checkTreeNode 11 72 11 [2,4,10,1,8,5,0,7,0,3] [] [] t144858 = true := by
  decide +kernel
def t144857 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t144857_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,0,7,0,3] [10] [] t144857 = true := by
  decide +kernel
def t144856 : CertTree := (.conflictDup 3 5 8 10)
theorem t144856_ok : checkTreeNode 11 72 11 [2,4,0,1,10,5,7,9,8,3] [] [] t144856 = true := by
  decide +kernel
def t144855 : CertTree := (.conflictDup 2 4 8 10)
theorem t144855_ok : checkTreeNode 11 72 11 [2,4,10,1,0,5,7,9,8,3] [] [] t144855 = true := by
  decide +kernel
def t144854 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144854_ok : checkTreeNode 11 72 11 [2,4,0,1,0,5,7,9,8,3] [10] [] t144854 = true := by
  decide +kernel
def t144853 : CertTree := (.advance 8 10 t178686)
theorem t144853_ok : checkTreeNode 11 72 11 [2,4,0,1,9,5,7,0,8,3] [] [] t144853 = true := by
  dsimp only [t144853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178686_ok]
  decide +kernel
def t144852 : CertTree := (.conflictDup 4 6 8 10)
theorem t144852_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,7,0,10,3] [] [] t144852 = true := by
  decide +kernel
def t144851 : CertTree := (.branch false t178683 [(2,t178684),(8,t178685)])
theorem t144851_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,7,10,0,3] [] [] t144851 = true := by
  dsimp only [t144851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178683_ok,t178684_ok,t178685_ok]
  decide +kernel
def t144850 : CertTree := (.conflictDup 1 3 3 6)
theorem t144850_ok : checkTreeNode 11 72 11 [2,4,10,1,8,5,7,0,0,3] [] [] t144850 = true := by
  decide +kernel
def t144849 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144849_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,7,0,0,3] [10] [] t144849 = true := by
  decide +kernel
def t144848 : CertTree := (.conflictDup 3 6 8 10)
theorem t144848_ok : checkTreeNode 11 72 11 [2,4,0,1,7,5,0,9,10,3] [] [] t144848 = true := by
  decide +kernel
def t144847 : CertTree := (.branch false t178680 [(2,t178681),(8,t178682)])
theorem t144847_ok : checkTreeNode 11 72 11 [2,4,0,1,7,5,10,9,0,3] [] [] t144847 = true := by
  dsimp only [t144847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178680_ok,t178681_ok,t178682_ok]
  decide +kernel
def t144846 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t144846_ok : checkTreeNode 11 72 11 [2,4,10,1,7,5,0,9,0,3] [] [] t144846 = true := by
  decide +kernel
def t144845 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144845_ok : checkTreeNode 11 72 11 [2,4,0,1,7,5,0,9,0,3] [10] [] t144845 = true := by
  decide +kernel
def t144844 : CertTree := (.conflictDup 3 6 8 10)
theorem t144844_ok : checkTreeNode 11 72 11 [2,4,0,1,7,5,9,0,10,3] [] [] t144844 = true := by
  decide +kernel
def t144843 : CertTree := (.branch false t178677 [(2,t178678),(8,t178679)])
theorem t144843_ok : checkTreeNode 11 72 11 [2,4,0,1,7,5,9,10,0,3] [] [] t144843 = true := by
  dsimp only [t144843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178677_ok,t178678_ok,t178679_ok]
  decide +kernel
def t144842 : CertTree := (.conflictDup 1 3 5 7)
theorem t144842_ok : checkTreeNode 11 72 11 [2,4,10,1,7,5,9,0,0,3] [] [] t144842 = true := by
  decide +kernel
def t144841 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144841_ok : checkTreeNode 11 72 11 [2,4,0,1,7,5,9,0,0,3] [10] [] t144841 = true := by
  decide +kernel
def t144840 : CertTree := (.branch false t178673 [(1,t178674),(4,t178675),(6,t178676)])
theorem t144840_ok : checkTreeNode 11 72 11 [2,0,9,1,0,6,0,5,3,4] [] [] t144840 = true := by
  dsimp only [t144840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178673_ok,t178674_ok,t178675_ok,t178676_ok]
  decide +kernel
def t144839 : CertTree := (.advance 0 2 t178672)
theorem t144839_ok : checkTreeNode 11 72 11 [2,9,0,1,0,6,10,5,3,4] [] [] t144839 = true := by
  dsimp only [t144839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178672_ok]
  decide +kernel
def t144838 : CertTree := (.conflictDup 0 2 3 5)
theorem t144838_ok : checkTreeNode 11 72 11 [2,9,0,1,10,6,0,5,3,4] [] [] t144838 = true := by
  decide +kernel
def t144837 : CertTree := (.conflictDup 0 2 2 4)
theorem t144837_ok : checkTreeNode 11 72 11 [2,9,10,1,0,6,0,5,3,4] [] [] t144837 = true := by
  decide +kernel
def t144836 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t144836_ok : checkTreeNode 11 72 11 [2,9,0,1,0,6,0,5,3,4] [10] [] t144836 = true := by
  decide +kernel
def t105654 : CertTree := (.advance 8 10 t144902)
theorem t105654_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,5,8,7,3] [] [] t105654 = true := by
  dsimp only [t105654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144902_ok]
  decide +kernel
def t105653 : CertTree := (.conflictDup 3 5 8 10)
theorem t105653_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,5,8,7,3] [] [] t105653 = true := by
  decide +kernel
def t105652 : CertTree := (.conflictDup 2 4 8 10)
theorem t105652_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,5,8,7,3] [] [] t105652 = true := by
  decide +kernel
def t105651 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105651_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,5,8,7,3] [9] [] t105651 = true := by
  decide +kernel
def t105650 : CertTree := (.advance 8 10 t144901)
theorem t105650_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,5,9,7,3] [] [] t105650 = true := by
  dsimp only [t105650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144901_ok]
  decide +kernel
def t105649 : CertTree := (.conflictDup 3 5 8 10)
theorem t105649_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,5,0,7,3] [] [] t105649 = true := by
  decide +kernel
def t105648 : CertTree := (.conflictDup 2 4 8 10)
theorem t105648_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,5,0,7,3] [] [] t105648 = true := by
  decide +kernel
def t105647 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t105647_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,5,0,7,3] [9] [] t105647 = true := by
  decide +kernel
def t105646 : CertTree := (.advance 8 10 t144900)
theorem t105646_ok : checkTreeNode 11 72 10 [2,4,0,1,8,0,5,0,7,3] [] [] t105646 = true := by
  dsimp only [t105646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144900_ok]
  decide +kernel
def t105645 : CertTree := (.branch false t144897 [(2,t144898),(4,t144899)])
theorem t105645_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,5,7,8,3] [] [] t105645 = true := by
  dsimp only [t105645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144897_ok,t144898_ok,t144899_ok]
  decide +kernel
def t105644 : CertTree := (.advance 3 5 t144896)
theorem t105644_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,5,7,8,3] [] [] t105644 = true := by
  dsimp only [t105644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144896_ok]
  decide +kernel
def t105643 : CertTree := (.conflictDup 0 3 7 9)
theorem t105643_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,5,7,8,3] [] [] t105643 = true := by
  decide +kernel
def t105642 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105642_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,5,7,8,3] [9] [] t105642 = true := by
  decide +kernel
def t105641 : CertTree := (.conflictDup 6 8 8 10)
theorem t105641_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,5,7,9,3] [] [] t105641 = true := by
  decide +kernel
def t105640 : CertTree := (.advance 3 5 t144895)
theorem t105640_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,5,7,0,3] [] [] t105640 = true := by
  dsimp only [t105640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144895_ok]
  decide +kernel
def t105639 : CertTree := (.conflictDup 1 3 5 7)
theorem t105639_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,5,7,0,3] [] [] t105639 = true := by
  decide +kernel
def t105638 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105638_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,5,7,0,3] [9] [] t105638 = true := by
  decide +kernel
def t105637 : CertTree := (.branch false t144891 [(2,t144892),(5,t144893),(8,t144894)])
theorem t105637_ok : checkTreeNode 11 72 10 [2,4,0,1,8,0,5,7,0,3] [] [] t105637 = true := by
  dsimp only [t105637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144891_ok,t144892_ok,t144893_ok,t144894_ok]
  decide +kernel
def t105636 : CertTree := (.branch false t144888 [(2,t144889),(4,t144890)])
theorem t105636_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,5,9,8,3] [] [] t105636 = true := by
  dsimp only [t105636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144888_ok,t144889_ok,t144890_ok]
  decide +kernel
def t105635 : CertTree := (.advance 3 5 t144887)
theorem t105635_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,5,0,8,3] [] [] t105635 = true := by
  dsimp only [t105635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144887_ok]
  decide +kernel
def t105634 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t105634_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,5,0,8,3] [] [] t105634 = true := by
  decide +kernel
def t105633 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t105633_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,5,0,8,3] [9] [] t105633 = true := by
  decide +kernel
def t105632 : CertTree := (.conflictDup 5 7 8 10)
theorem t105632_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,5,8,9,3] [] [] t105632 = true := by
  decide +kernel
def t105631 : CertTree := (.advance 3 5 t144886)
theorem t105631_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,5,8,0,3] [] [] t105631 = true := by
  dsimp only [t105631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144886_ok]
  decide +kernel
def t105630 : CertTree := (.conflictDup 1 3 6 8)
theorem t105630_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,5,8,0,3] [] [] t105630 = true := by
  decide +kernel
def t105629 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105629_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,5,8,0,3] [9] [] t105629 = true := by
  decide +kernel
def t105628 : CertTree := (.branch false t144882 [(2,t144883),(7,t144884),(8,t144885)])
theorem t105628_ok : checkTreeNode 11 72 10 [2,4,0,1,8,7,5,0,0,3] [] [] t105628 = true := by
  dsimp only [t105628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144882_ok,t144883_ok,t144884_ok,t144885_ok]
  decide +kernel
def t105627 : CertTree := (.branch false t144878 [(2,t144879),(5,t144880),(7,t144881)])
theorem t105627_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,5,0,9,3] [] [] t105627 = true := by
  dsimp only [t105627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144878_ok,t144879_ok,t144880_ok,t144881_ok]
  decide +kernel
def t105626 : CertTree := (.branch false t144874 [(2,t144875),(5,t144876),(8,t144877)])
theorem t105626_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,5,9,0,3] [] [] t105626 = true := by
  dsimp only [t105626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144874_ok,t144875_ok,t144876_ok,t144877_ok]
  decide +kernel
def t105625 : CertTree := (.branch false t144870 [(2,t144871),(7,t144872),(8,t144873)])
theorem t105625_ok : checkTreeNode 11 72 10 [2,4,0,1,7,9,5,0,0,3] [] [] t105625 = true := by
  dsimp only [t105625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144870_ok,t144871_ok,t144872_ok,t144873_ok]
  decide +kernel
def t105624 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t105624_ok : checkTreeNode 11 72 10 [2,4,9,1,7,0,5,0,0,3] [] [] t105624 = true := by
  decide +kernel
def t105623 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t105623_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,5,0,0,3] [9] [] t105623 = true := by
  decide +kernel
def t105622 : CertTree := (.advance 8 10 t144869)
theorem t105622_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,9,8,7,3] [] [] t105622 = true := by
  dsimp only [t105622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144869_ok]
  decide +kernel
def t105621 : CertTree := (.conflictDup 3 5 8 10)
theorem t105621_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,0,8,7,3] [] [] t105621 = true := by
  decide +kernel
def t105620 : CertTree := (.conflictDup 2 4 8 10)
theorem t105620_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,0,8,7,3] [] [] t105620 = true := by
  decide +kernel
def t105619 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t105619_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,0,8,7,3] [9] [] t105619 = true := by
  decide +kernel
def t105618 : CertTree := (.advance 8 10 t144868)
theorem t105618_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,8,9,7,3] [] [] t105618 = true := by
  dsimp only [t105618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144868_ok]
  decide +kernel
def t105617 : CertTree := (.conflictDup 3 5 8 10)
theorem t105617_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,8,0,7,3] [] [] t105617 = true := by
  decide +kernel
def t105616 : CertTree := (.conflictDup 2 4 8 10)
theorem t105616_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,8,0,7,3] [] [] t105616 = true := by
  decide +kernel
def t105615 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t105615_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,8,0,7,3] [9] [] t105615 = true := by
  decide +kernel
def t105614 : CertTree := (.advance 8 10 t144867)
theorem t105614_ok : checkTreeNode 11 72 10 [2,4,0,1,8,5,0,0,7,3] [] [] t105614 = true := by
  dsimp only [t105614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144867_ok]
  decide +kernel
def t105613 : CertTree := (.branch false t144864 [(2,t144865),(4,t144866)])
theorem t105613_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,9,7,8,3] [] [] t105613 = true := by
  dsimp only [t105613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144864_ok,t144865_ok,t144866_ok]
  decide +kernel
def t105612 : CertTree := (.conflictDup 3 6 7 9)
theorem t105612_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,0,7,8,3] [] [] t105612 = true := by
  decide +kernel
def t105611 : CertTree := (.conflictDup 0 3 7 9)
theorem t105611_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,0,7,8,3] [] [] t105611 = true := by
  decide +kernel
def t105610 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t105610_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,0,7,8,3] [9] [] t105610 = true := by
  decide +kernel
def t105609 : CertTree := (.branch false t144861 [(2,t144862),(4,t144863)])
theorem t105609_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,8,7,9,3] [] [] t105609 = true := by
  dsimp only [t105609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144861_ok,t144862_ok,t144863_ok]
  decide +kernel
def t105608 : CertTree := (.conflictDup 3 6 6 8)
theorem t105608_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,8,7,0,3] [] [] t105608 = true := by
  decide +kernel
def t105607 : CertTree := (.conflictDup 0 3 6 8)
theorem t105607_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,8,7,0,3] [] [] t105607 = true := by
  decide +kernel
def t105606 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105606_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,8,7,0,3] [9] [] t105606 = true := by
  decide +kernel
def t105605 : CertTree := (.branch false t144857 [(2,t144858),(6,t144859),(8,t144860)])
theorem t105605_ok : checkTreeNode 11 72 10 [2,4,0,1,8,5,0,7,0,3] [] [] t105605 = true := by
  dsimp only [t105605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144857_ok,t144858_ok,t144859_ok,t144860_ok]
  decide +kernel
def t105604 : CertTree := (.branch false t144854 [(2,t144855),(4,t144856)])
theorem t105604_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,7,9,8,3] [] [] t105604 = true := by
  dsimp only [t105604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144854_ok,t144855_ok,t144856_ok]
  decide +kernel
def t105603 : CertTree := (.advance 3 5 t144853)
theorem t105603_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,7,0,8,3] [] [] t105603 = true := by
  dsimp only [t105603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144853_ok]
  decide +kernel
def t105602 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t105602_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,7,0,8,3] [] [] t105602 = true := by
  decide +kernel
def t105601 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t105601_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,7,0,8,3] [9] [] t105601 = true := by
  decide +kernel
def t105600 : CertTree := (.conflictDup 5 7 8 10)
theorem t105600_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,7,8,9,3] [] [] t105600 = true := by
  decide +kernel
def t105599 : CertTree := (.conflictDup 3 6 6 8)
theorem t105599_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,7,8,0,3] [] [] t105599 = true := by
  decide +kernel
def t105598 : CertTree := (.conflictDup 0 3 6 8)
theorem t105598_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,7,8,0,3] [] [] t105598 = true := by
  decide +kernel
def t105597 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105597_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,7,8,0,3] [9] [] t105597 = true := by
  decide +kernel
def t105596 : CertTree := (.branch false t144849 [(2,t144850),(7,t144851),(8,t144852)])
theorem t105596_ok : checkTreeNode 11 72 10 [2,4,0,1,8,5,7,0,0,3] [] [] t105596 = true := by
  dsimp only [t105596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144849_ok,t144850_ok,t144851_ok,t144852_ok]
  decide +kernel
def t105595 : CertTree := (.conflictDup 4 6 8 10)
theorem t105595_ok : checkTreeNode 11 72 10 [2,4,0,1,7,5,0,0,9,3] [] [] t105595 = true := by
  decide +kernel
def t105594 : CertTree := (.branch false t144845 [(2,t144846),(6,t144847),(8,t144848)])
theorem t105594_ok : checkTreeNode 11 72 10 [2,4,0,1,7,5,0,9,0,3] [] [] t105594 = true := by
  dsimp only [t105594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144845_ok,t144846_ok,t144847_ok,t144848_ok]
  decide +kernel
def t105593 : CertTree := (.branch false t144841 [(2,t144842),(7,t144843),(8,t144844)])
theorem t105593_ok : checkTreeNode 11 72 10 [2,4,0,1,7,5,9,0,0,3] [] [] t105593 = true := by
  dsimp only [t105593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144841_ok,t144842_ok,t144843_ok,t144844_ok]
  decide +kernel
def t105592 : CertTree := (.conflictDup 1 3 3 6)
theorem t105592_ok : checkTreeNode 11 72 10 [2,4,9,1,7,5,0,0,0,3] [] [] t105592 = true := by
  decide +kernel
def t105591 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t105591_ok : checkTreeNode 11 72 10 [2,4,0,1,7,5,0,0,0,3] [9] [] t105591 = true := by
  decide +kernel
def t105590 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t105590_ok : checkTreeNode 11 72 10 [2,0,0,1,0,6,9,5,3,4] [] [] t105590 = true := by
  decide +kernel
def t105589 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t105589_ok : checkTreeNode 11 72 10 [2,0,0,1,9,6,0,5,3,4] [] [] t105589 = true := by
  decide +kernel
def t105588 : CertTree := (.advance 2 4 t144840)
theorem t105588_ok : checkTreeNode 11 72 10 [2,0,9,1,0,6,0,5,3,4] [] [] t105588 = true := by
  dsimp only [t105588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144840_ok]
  decide +kernel
def t105587 : CertTree := (.branch false t144836 [(2,t144837),(4,t144838),(6,t144839)])
theorem t105587_ok : checkTreeNode 11 72 10 [2,9,0,1,0,6,0,5,3,4] [] [] t105587 = true := by
  dsimp only [t105587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144836_ok,t144837_ok,t144838_ok,t144839_ok]
  decide +kernel
def t105586 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105586_ok : checkTreeNode 11 72 10 [2,0,0,1,0,6,0,5,3,4] [9] [] t105586 = true := by
  decide +kernel
def t66530 : CertTree := (.branch false t105651 [(2,t105652),(4,t105653),(5,t105654)])
theorem t66530_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,5,8,7,3] [] [] t66530 = true := by
  dsimp only [t66530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105651_ok,t105652_ok,t105653_ok,t105654_ok]
  decide +kernel
def t66529 : CertTree := (.branch false t105647 [(2,t105648),(4,t105649),(7,t105650)])
theorem t66529_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,5,0,7,3] [] [] t66529 = true := by
  dsimp only [t66529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105647_ok,t105648_ok,t105649_ok,t105650_ok]
  decide +kernel
def t66528 : CertTree := (.advance 3 5 t105646)
theorem t66528_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,5,0,7,3] [] [] t66528 = true := by
  dsimp only [t66528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105646_ok]
  decide +kernel
def t66527 : CertTree := (.dual 10002 [(1429,p 0xa92838f2c52902946),(2857,p 0x84207962948),(1428,p 0x318c)] [])
theorem t66527_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,5,0,7,3] [] [] t66527 = true := by
  decide +kernel
def t66526 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t66526_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,5,0,7,3] [8] [] t66526 = true := by
  decide +kernel
def t66525 : CertTree := (.branch false t105642 [(2,t105643),(4,t105644),(5,t105645)])
theorem t66525_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,5,7,8,3] [] [] t66525 = true := by
  dsimp only [t66525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105642_ok,t105643_ok,t105644_ok,t105645_ok]
  decide +kernel
def t66524 : CertTree := (.branch false t105638 [(2,t105639),(4,t105640),(8,t105641)])
theorem t66524_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,5,7,0,3] [] [] t66524 = true := by
  dsimp only [t66524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105638_ok,t105639_ok,t105640_ok,t105641_ok]
  decide +kernel
def t66523 : CertTree := (.advance 3 5 t105637)
theorem t66523_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,5,7,0,3] [] [] t66523 = true := by
  dsimp only [t66523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105637_ok]
  decide +kernel
def t66522 : CertTree := (.conflictDup 1 3 6 8)
theorem t66522_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,5,7,0,3] [] [] t66522 = true := by
  decide +kernel
def t66521 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66521_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,5,7,0,3] [8] [] t66521 = true := by
  decide +kernel
def t66520 : CertTree := (.branch false t105633 [(2,t105634),(4,t105635),(7,t105636)])
theorem t66520_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,5,0,8,3] [] [] t66520 = true := by
  dsimp only [t66520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105633_ok,t105634_ok,t105635_ok,t105636_ok]
  decide +kernel
def t66519 : CertTree := (.branch false t105629 [(2,t105630),(4,t105631),(8,t105632)])
theorem t66519_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,5,8,0,3] [] [] t66519 = true := by
  dsimp only [t66519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105629_ok,t105630_ok,t105631_ok,t105632_ok]
  decide +kernel
def t66518 : CertTree := (.advance 3 5 t105628)
theorem t66518_ok : checkTreeNode 11 72 9 [2,4,0,1,8,7,5,0,0,3] [] [] t66518 = true := by
  dsimp only [t66518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105628_ok]
  decide +kernel
def t66517 : CertTree := (.conflictDup 1 3 5 7)
theorem t66517_ok : checkTreeNode 11 72 9 [2,4,8,1,0,7,5,0,0,3] [] [] t66517 = true := by
  decide +kernel
def t66516 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66516_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,5,0,0,3] [8] [] t66516 = true := by
  decide +kernel
def t66515 : CertTree := (.branch false t105623 [(2,t105624),(5,t105625),(7,t105626),(8,t105627)])
theorem t66515_ok : checkTreeNode 11 72 9 [2,4,0,1,7,0,5,0,0,3] [] [] t66515 = true := by
  dsimp only [t66515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105623_ok,t105624_ok,t105625_ok,t105626_ok,t105627_ok]
  decide +kernel
def t66514 : CertTree := (.branch false t105619 [(2,t105620),(4,t105621),(6,t105622)])
theorem t66514_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,8,7,3] [] [] t66514 = true := by
  dsimp only [t66514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105619_ok,t105620_ok,t105621_ok,t105622_ok]
  decide +kernel
def t66513 : CertTree := (.branch false t105615 [(2,t105616),(4,t105617),(7,t105618)])
theorem t66513_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,8,0,7,3] [] [] t66513 = true := by
  dsimp only [t66513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105615_ok,t105616_ok,t105617_ok,t105618_ok]
  decide +kernel
def t66512 : CertTree := (.advance 3 5 t105614)
theorem t66512_ok : checkTreeNode 11 72 9 [2,4,0,1,8,5,0,0,7,3] [] [] t66512 = true := by
  dsimp only [t66512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105614_ok]
  decide +kernel
def t66511 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t66511_ok : checkTreeNode 11 72 9 [2,4,8,1,0,5,0,0,7,3] [] [] t66511 = true := by
  decide +kernel
def t66510 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t66510_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,0,7,3] [8] [] t66510 = true := by
  decide +kernel
def t66509 : CertTree := (.branch false t105610 [(2,t105611),(4,t105612),(6,t105613)])
theorem t66509_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,7,8,3] [] [] t66509 = true := by
  dsimp only [t66509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105610_ok,t105611_ok,t105612_ok,t105613_ok]
  decide +kernel
def t66508 : CertTree := (.branch false t105606 [(2,t105607),(4,t105608),(8,t105609)])
theorem t66508_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,8,7,0,3] [] [] t66508 = true := by
  dsimp only [t66508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105606_ok,t105607_ok,t105608_ok,t105609_ok]
  decide +kernel
def t66507 : CertTree := (.advance 3 5 t105605)
theorem t66507_ok : checkTreeNode 11 72 9 [2,4,0,1,8,5,0,7,0,3] [] [] t66507 = true := by
  dsimp only [t66507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105605_ok]
  decide +kernel
def t66506 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66506_ok : checkTreeNode 11 72 9 [2,4,8,1,0,5,0,7,0,3] [] [] t66506 = true := by
  decide +kernel
def t66505 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t66505_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,7,0,3] [8] [] t66505 = true := by
  decide +kernel
def t66504 : CertTree := (.branch false t105601 [(2,t105602),(4,t105603),(7,t105604)])
theorem t66504_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,7,0,8,3] [] [] t66504 = true := by
  dsimp only [t66504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105601_ok,t105602_ok,t105603_ok,t105604_ok]
  decide +kernel
def t66503 : CertTree := (.branch false t105597 [(2,t105598),(4,t105599),(8,t105600)])
theorem t66503_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,7,8,0,3] [] [] t66503 = true := by
  dsimp only [t66503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105597_ok,t105598_ok,t105599_ok,t105600_ok]
  decide +kernel
def t66502 : CertTree := (.advance 3 5 t105596)
theorem t66502_ok : checkTreeNode 11 72 9 [2,4,0,1,8,5,7,0,0,3] [] [] t66502 = true := by
  dsimp only [t66502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105596_ok]
  decide +kernel
def t66501 : CertTree := (.conflictDup 1 3 5 7)
theorem t66501_ok : checkTreeNode 11 72 9 [2,4,8,1,0,5,7,0,0,3] [] [] t66501 = true := by
  decide +kernel
def t66500 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66500_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,7,0,0,3] [8] [] t66500 = true := by
  decide +kernel
def t66499 : CertTree := (.branch false t105591 [(2,t105592),(6,t105593),(7,t105594),(8,t105595)])
theorem t66499_ok : checkTreeNode 11 72 9 [2,4,0,1,7,5,0,0,0,3] [] [] t66499 = true := by
  dsimp only [t66499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105591_ok,t105592_ok,t105593_ok,t105594_ok,t105595_ok]
  decide +kernel
def t66498 : CertTree := (.branch false t105586 [(1,t105587),(2,t105588),(4,t105589),(6,t105590)])
theorem t66498_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,0,5,3,4] [] [] t66498 = true := by
  dsimp only [t66498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105586_ok,t105587_ok,t105588_ok,t105589_ok,t105590_ok]
  decide +kernel
def t35253 : CertTree := (.branch false t66526 [(2,t66527),(4,t66528),(5,t66529),(7,t66530)])
theorem t35253_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,5,0,7,3] [] [] t35253 = true := by
  dsimp only [t35253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66526_ok,t66527_ok,t66528_ok,t66529_ok,t66530_ok]
  decide +kernel
def t35252 : CertTree := (.branch false t66521 [(2,t66522),(4,t66523),(5,t66524),(8,t66525)])
theorem t35252_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,5,7,0,3] [] [] t35252 = true := by
  dsimp only [t35252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66521_ok,t66522_ok,t66523_ok,t66524_ok,t66525_ok]
  decide +kernel
def t35251 : CertTree := (.branch false t66516 [(2,t66517),(4,t66518),(7,t66519),(8,t66520)])
theorem t35251_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,5,0,0,3] [] [] t35251 = true := by
  dsimp only [t35251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66516_ok,t66517_ok,t66518_ok,t66519_ok,t66520_ok]
  decide +kernel
def t35250 : CertTree := (.advance 3 5 t66515)
theorem t35250_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,5,0,0,3] [] [] t35250 = true := by
  dsimp only [t35250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66515_ok]
  decide +kernel
def t35249 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t35249_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,5,0,0,3] [] [] t35249 = true := by
  decide +kernel
def t35248 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t35248_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,5,0,0,3] [7] [] t35248 = true := by
  decide +kernel
def t35247 : CertTree := (.branch false t66510 [(2,t66511),(4,t66512),(6,t66513),(7,t66514)])
theorem t35247_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,0,7,3] [] [] t35247 = true := by
  dsimp only [t35247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66510_ok,t66511_ok,t66512_ok,t66513_ok,t66514_ok]
  decide +kernel
def t35246 : CertTree := (.branch false t66505 [(2,t66506),(4,t66507),(6,t66508),(8,t66509)])
theorem t35246_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,7,0,3] [] [] t35246 = true := by
  dsimp only [t35246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66505_ok,t66506_ok,t66507_ok,t66508_ok,t66509_ok]
  decide +kernel
def t35245 : CertTree := (.branch false t66500 [(2,t66501),(4,t66502),(7,t66503),(8,t66504)])
theorem t35245_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,7,0,0,3] [] [] t35245 = true := by
  dsimp only [t35245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66500_ok,t66501_ok,t66502_ok,t66503_ok,t66504_ok]
  decide +kernel
def t35244 : CertTree := (.advance 3 5 t66499)
theorem t35244_ok : checkTreeNode 11 72 8 [2,4,0,1,7,5,0,0,0,3] [] [] t35244 = true := by
  dsimp only [t35244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66499_ok]
  decide +kernel
def t35243 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t35243_ok : checkTreeNode 11 72 8 [2,4,7,1,0,5,0,0,0,3] [] [] t35243 = true := by
  decide +kernel
def t35242 : CertTree := (.dual 10001 [(588,p 0x1555320e61e314824418820c2),(588,p 0x1555120e61e314824418820c2),(589,p 0x155511ce61e314824418818c2),(1176,p 0x1544739c294a)] [])
theorem t35242_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,0,0,3] [7] [] t35242 = true := by
  decide +kernel
def t35241 : CertTree := (.advance 7 9 t66498)
theorem t35241_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,0,5,3,4] [] [] t35241 = true := by
  dsimp only [t35241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66498_ok]
  decide +kernel
def t15835 : CertTree := (.branch false t35248 [(2,t35249),(4,t35250),(5,t35251),(7,t35252),(8,t35253)])
theorem t15835_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,5,0,0,3] [] [] t15835 = true := by
  dsimp only [t15835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35248_ok,t35249_ok,t35250_ok,t35251_ok,t35252_ok,t35253_ok]
  decide +kernel
def t15834 : CertTree := (.branch false t35242 [(2,t35243),(4,t35244),(6,t35245),(7,t35246),(8,t35247)])
theorem t15834_ok : checkTreeNode 11 72 7 [2,4,0,1,0,5,0,0,0,3] [] [] t15834 = true := by
  dsimp only [t15834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35242_ok,t35243_ok,t35244_ok,t35245_ok,t35246_ok,t35247_ok]
  decide +kernel
def t15833 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082),(1,p 0x318c)] [])
theorem t15833_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,6,5,3,4] [] [] t15833 = true := by
  decide +kernel
def t15832 : CertTree := (.advance 8 10 t35241)
theorem t15832_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,0,5,3,4] [] [] t15832 = true := by
  dsimp only [t15832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35241_ok]
  decide +kernel
def t15831 : CertTree := (.conflictDup 3 5 8 10)
theorem t15831_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,0,5,3,4] [] [] t15831 = true := by
  decide +kernel
def t15830 : CertTree := (.conflictDup 2 4 8 10)
theorem t15830_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,0,5,3,4] [] [] t15830 = true := by
  decide +kernel
def t15829 : CertTree := (.conflictDup 0 2 7 9)
theorem t15829_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,0,5,3,4] [] [] t15829 = true := by
  decide +kernel
def t15828 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15828_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,0,5,3,4] [6] [] t15828 = true := by
  decide +kernel
def t5451 : CertTree := (.advance 0 2 t15835)
theorem t5451_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,5,0,0,3] [] [] t5451 = true := by
  dsimp only [t5451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15835_ok]
  decide +kernel
def t5450 : CertTree := (.advance 0 2 t15834)
theorem t5450_ok : checkTreeNode 11 72 6 [2,4,0,1,0,5,0,0,0,3] [] [] t5450 = true := by
  dsimp only [t5450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15834_ok]
  decide +kernel
def t5449 : CertTree := (.conflictDup 0 2 3 5)
theorem t5449_ok : checkTreeNode 11 72 6 [2,4,0,1,5,0,0,0,0,3] [] [] t5449 = true := by
  decide +kernel
def t5448 : CertTree := (.conflictDup 0 2 2 4)
theorem t5448_ok : checkTreeNode 11 72 6 [2,4,5,1,0,0,0,0,0,3] [] [] t5448 = true := by
  decide +kernel
def t5447 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t5447_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,0,0,3] [5] [] t5447 = true := by
  decide +kernel
def t5446 : CertTree := (.branch false t15828 [(1,t15829),(2,t15830),(4,t15831),(5,t15832),(6,t15833)])
theorem t5446_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,5,3,4] [] [] t5446 = true := by
  dsimp only [t5446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15828_ok,t15829_ok,t15830_ok,t15831_ok,t15832_ok,t15833_ok]
  decide +kernel
end Pure11L72
