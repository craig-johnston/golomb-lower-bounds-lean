import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210734 : CertTree := (.conflictDup 0 4 7 11)
theorem t210734_ok : checkTreeNode 12 85 17 [1,5,16,4,11,8,13,14,3,7,2] [] [] t210734 = true := by
  decide +kernel
def t210733 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210733_ok : checkTreeNode 12 85 17 [1,5,0,4,11,8,13,14,3,7,2] [16] [] t210733 = true := by
  decide +kernel
def t209728 : CertTree := (.conflictDup 0 4 7 11)
theorem t209728_ok : checkTreeNode 12 85 16 [1,5,15,4,14,8,11,13,3,7,2] [] [] t209728 = true := by
  decide +kernel
def t209727 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209727_ok : checkTreeNode 12 85 16 [1,5,0,4,14,8,11,13,3,7,2] [15] [] t209727 = true := by
  decide +kernel
def t209726 : CertTree := (.branch false t210733 [(2,t210734)])
theorem t209726_ok : checkTreeNode 12 85 16 [1,5,0,4,11,8,13,14,3,7,2] [] [] t209726 = true := by
  dsimp only [t209726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210733_ok,t210734_ok]
  decide +kernel
def t206271 : CertTree := (.conflictDup 4 6 7 11)
theorem t206271_ok : checkTreeNode 12 85 15 [1,5,0,4,14,11,8,13,3,7,2] [] [] t206271 = true := by
  decide +kernel
def t206270 : CertTree := (.conflictDup 1 4 7 10)
theorem t206270_ok : checkTreeNode 12 85 15 [1,5,14,4,0,11,8,13,3,7,2] [] [] t206270 = true := by
  decide +kernel
def t206269 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206269_ok : checkTreeNode 12 85 15 [1,5,0,4,0,11,8,13,3,7,2] [14] [] t206269 = true := by
  decide +kernel
def t206268 : CertTree := (.conflictDup 4 6 7 10)
theorem t206268_ok : checkTreeNode 12 85 15 [1,5,0,4,13,11,8,14,3,7,2] [] [] t206268 = true := by
  decide +kernel
def t206267 : CertTree := (.conflictDup 1 3 5 7)
theorem t206267_ok : checkTreeNode 12 85 15 [1,5,14,4,13,11,8,0,3,7,2] [] [] t206267 = true := by
  decide +kernel
def t206266 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206266_ok : checkTreeNode 12 85 15 [1,5,0,4,13,11,8,0,3,7,2] [14] [] t206266 = true := by
  decide +kernel
def t206265 : CertTree := (.conflictDup 4 6 7 10)
theorem t206265_ok : checkTreeNode 12 85 15 [1,5,0,4,11,13,8,14,3,7,2] [] [] t206265 = true := by
  decide +kernel
def t206264 : CertTree := (.conflictDup 0 4 4 6)
theorem t206264_ok : checkTreeNode 12 85 15 [1,5,14,4,11,13,8,0,3,7,2] [] [] t206264 = true := by
  decide +kernel
def t206263 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206263_ok : checkTreeNode 12 85 15 [1,5,0,4,11,13,8,0,3,7,2] [14] [] t206263 = true := by
  decide +kernel
def t206262 : CertTree := (.branch false t209727 [(2,t209728)])
theorem t206262_ok : checkTreeNode 12 85 15 [1,5,0,4,14,8,11,13,3,7,2] [] [] t206262 = true := by
  dsimp only [t206262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209727_ok,t209728_ok]
  decide +kernel
def t206261 : CertTree := (.conflictDup 1 4 7 10)
theorem t206261_ok : checkTreeNode 12 85 15 [1,5,14,4,0,8,11,13,3,7,2] [] [] t206261 = true := by
  decide +kernel
def t206260 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206260_ok : checkTreeNode 12 85 15 [1,5,0,4,0,8,11,13,3,7,2] [14] [] t206260 = true := by
  decide +kernel
def t206259 : CertTree := (.conflictDup 3 5 7 9)
theorem t206259_ok : checkTreeNode 12 85 15 [1,5,0,4,13,8,11,14,3,7,2] [] [] t206259 = true := by
  decide +kernel
def t206258 : CertTree := (.conflictDup 1 3 5 7)
theorem t206258_ok : checkTreeNode 12 85 15 [1,5,14,4,13,8,11,0,3,7,2] [] [] t206258 = true := by
  decide +kernel
def t206257 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206257_ok : checkTreeNode 12 85 15 [1,5,0,4,13,8,11,0,3,7,2] [14] [] t206257 = true := by
  decide +kernel
def t206256 : CertTree := (.advance 3 5 t209726)
theorem t206256_ok : checkTreeNode 12 85 15 [1,5,0,4,11,8,13,14,3,7,2] [] [] t206256 = true := by
  dsimp only [t206256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209726_ok]
  decide +kernel
def t206255 : CertTree := (.conflictDup 1 3 4 6)
theorem t206255_ok : checkTreeNode 12 85 15 [1,5,14,4,11,8,13,0,3,7,2] [] [] t206255 = true := by
  decide +kernel
def t206254 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206254_ok : checkTreeNode 12 85 15 [1,5,0,4,11,8,13,0,3,7,2] [14] [] t206254 = true := by
  decide +kernel
def t206253 : CertTree := (.conflictDup 3 6 7 11)
theorem t206253_ok : checkTreeNode 12 85 15 [1,5,0,4,14,7,9,12,3,8,2] [] [] t206253 = true := by
  decide +kernel
def t206252 : CertTree := (.conflictDup 1 4 7 10)
theorem t206252_ok : checkTreeNode 12 85 15 [1,5,14,4,0,7,9,12,3,8,2] [] [] t206252 = true := by
  decide +kernel
def t206251 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206251_ok : checkTreeNode 12 85 15 [1,5,0,4,0,7,9,12,3,8,2] [14] [] t206251 = true := by
  decide +kernel
def t206250 : CertTree := (.conflictDup 5 7 7 9)
theorem t206250_ok : checkTreeNode 12 85 15 [1,5,0,4,7,9,8,14,3,10,2] [] [] t206250 = true := by
  decide +kernel
def t206249 : CertTree := (.conflictDup 0 4 4 7)
theorem t206249_ok : checkTreeNode 12 85 15 [1,5,14,4,7,9,8,0,3,10,2] [] [] t206249 = true := by
  decide +kernel
def t206248 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206248_ok : checkTreeNode 12 85 15 [1,5,0,4,7,9,8,0,3,10,2] [14] [] t206248 = true := by
  decide +kernel
def t196846 : CertTree := (.branch false t206269 [(2,t206270),(4,t206271)])
theorem t196846_ok : checkTreeNode 12 85 14 [1,5,0,4,0,11,8,13,3,7,2] [] [] t196846 = true := by
  dsimp only [t196846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206269_ok,t206270_ok,t206271_ok]
  decide +kernel
def t196845 : CertTree := (.branch false t206266 [(2,t206267),(7,t206268)])
theorem t196845_ok : checkTreeNode 12 85 14 [1,5,0,4,13,11,8,0,3,7,2] [] [] t196845 = true := by
  dsimp only [t196845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206266_ok,t206267_ok,t206268_ok]
  decide +kernel
def t196844 : CertTree := (.conflictDup 0 3 5 7)
theorem t196844_ok : checkTreeNode 12 85 14 [1,5,13,4,0,11,8,0,3,7,2] [] [] t196844 = true := by
  decide +kernel
def t196843 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196843_ok : checkTreeNode 12 85 14 [1,5,0,4,0,11,8,0,3,7,2] [13] [] t196843 = true := by
  decide +kernel
def t196842 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t196842_ok : checkTreeNode 12 85 14 [1,5,0,4,11,0,8,13,3,7,2] [] [] t196842 = true := by
  decide +kernel
def t196841 : CertTree := (.branch false t206263 [(2,t206264),(7,t206265)])
theorem t196841_ok : checkTreeNode 12 85 14 [1,5,0,4,11,13,8,0,3,7,2] [] [] t196841 = true := by
  dsimp only [t196841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206263_ok,t206264_ok,t206265_ok]
  decide +kernel
def t196840 : CertTree := (.dual 6 [(1,p 0x1725071e318a)] [])
theorem t196840_ok : checkTreeNode 12 85 14 [1,5,13,4,11,0,8,0,3,7,2] [] [] t196840 = true := by
  decide +kernel
def t196839 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196839_ok : checkTreeNode 12 85 14 [1,5,0,4,11,0,8,0,3,7,2] [13] [] t196839 = true := by
  decide +kernel
def t196838 : CertTree := (.branch false t206260 [(2,t206261),(4,t206262)])
theorem t196838_ok : checkTreeNode 12 85 14 [1,5,0,4,0,8,11,13,3,7,2] [] [] t196838 = true := by
  dsimp only [t196838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206260_ok,t206261_ok,t206262_ok]
  decide +kernel
def t196837 : CertTree := (.branch false t206257 [(2,t206258),(7,t206259)])
theorem t196837_ok : checkTreeNode 12 85 14 [1,5,0,4,13,8,11,0,3,7,2] [] [] t196837 = true := by
  dsimp only [t196837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206257_ok,t206258_ok,t206259_ok]
  decide +kernel
def t196836 : CertTree := (.conflictDup 0 3 5 7)
theorem t196836_ok : checkTreeNode 12 85 14 [1,5,13,4,0,8,11,0,3,7,2] [] [] t196836 = true := by
  decide +kernel
def t196835 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196835_ok : checkTreeNode 12 85 14 [1,5,0,4,0,8,11,0,3,7,2] [13] [] t196835 = true := by
  decide +kernel
def t196834 : CertTree := (.conflictDup 3 6 7 10)
theorem t196834_ok : checkTreeNode 12 85 14 [1,5,0,4,11,8,0,13,3,7,2] [] [] t196834 = true := by
  decide +kernel
def t196833 : CertTree := (.branch false t206254 [(2,t206255),(7,t206256)])
theorem t196833_ok : checkTreeNode 12 85 14 [1,5,0,4,11,8,13,0,3,7,2] [] [] t196833 = true := by
  dsimp only [t196833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206254_ok,t206255_ok,t206256_ok]
  decide +kernel
def t196832 : CertTree := (.conflictDup 0 3 4 6)
theorem t196832_ok : checkTreeNode 12 85 14 [1,5,13,4,11,8,0,0,3,7,2] [] [] t196832 = true := by
  decide +kernel
def t196831 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t196831_ok : checkTreeNode 12 85 14 [1,5,0,4,11,8,0,0,3,7,2] [13] [] t196831 = true := by
  decide +kernel
def t196830 : CertTree := (.branch false t206251 [(2,t206252),(4,t206253)])
theorem t196830_ok : checkTreeNode 12 85 14 [1,5,0,4,0,7,9,12,3,8,2] [] [] t196830 = true := by
  dsimp only [t196830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206251_ok,t206252_ok,t206253_ok]
  decide +kernel
def t196829 : CertTree := (.branch false t206248 [(2,t206249),(7,t206250)])
theorem t196829_ok : checkTreeNode 12 85 14 [1,5,0,4,7,9,8,0,3,10,2] [] [] t196829 = true := by
  dsimp only [t196829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206248_ok,t206249_ok,t206250_ok]
  decide +kernel
def t176827 : CertTree := (.branch false t196843 [(2,t196844),(4,t196845),(7,t196846)])
theorem t176827_ok : checkTreeNode 12 85 13 [1,5,0,4,0,11,8,0,3,7,2] [] [] t176827 = true := by
  dsimp only [t176827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196843_ok,t196844_ok,t196845_ok,t196846_ok]
  decide +kernel
def t176826 : CertTree := (.branch false t196839 [(2,t196840),(5,t196841),(7,t196842)])
theorem t176826_ok : checkTreeNode 12 85 13 [1,5,0,4,11,0,8,0,3,7,2] [] [] t176826 = true := by
  dsimp only [t176826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196839_ok,t196840_ok,t196841_ok,t196842_ok]
  decide +kernel
def t176825 : CertTree := (.branch false t196835 [(2,t196836),(4,t196837),(7,t196838)])
theorem t176825_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,11,0,3,7,2] [] [] t176825 = true := by
  dsimp only [t176825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196835_ok,t196836_ok,t196837_ok,t196838_ok]
  decide +kernel
def t176824 : CertTree := (.branch false t196831 [(2,t196832),(6,t196833),(7,t196834)])
theorem t176824_ok : checkTreeNode 12 85 13 [1,5,0,4,11,8,0,0,3,7,2] [] [] t176824 = true := by
  dsimp only [t176824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196831_ok,t196832_ok,t196833_ok,t196834_ok]
  decide +kernel
def t176823 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t176823_ok : checkTreeNode 12 85 13 [1,5,0,4,0,9,7,12,3,8,2] [] [] t176823 = true := by
  decide +kernel
def t176822 : CertTree := (.conflictDup 3 5 5 7)
theorem t176822_ok : checkTreeNode 12 85 13 [1,5,0,4,12,9,7,0,3,8,2] [] [] t176822 = true := by
  decide +kernel
def t176821 : CertTree := (.conflictDup 2 4 5 7)
theorem t176821_ok : checkTreeNode 12 85 13 [1,5,12,4,0,9,7,0,3,8,2] [] [] t176821 = true := by
  decide +kernel
def t176820 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176820_ok : checkTreeNode 12 85 13 [1,5,0,4,0,9,7,0,3,8,2] [12] [] t176820 = true := by
  decide +kernel
def t176819 : CertTree := (.advance 8 11 t196830)
theorem t176819_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,9,12,3,8,2] [] [] t176819 = true := by
  dsimp only [t176819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196830_ok]
  decide +kernel
def t176818 : CertTree := (.conflictDup 3 5 5 7)
theorem t176818_ok : checkTreeNode 12 85 13 [1,5,0,4,12,7,9,0,3,8,2] [] [] t176818 = true := by
  decide +kernel
def t176817 : CertTree := (.conflictDup 2 4 5 7)
theorem t176817_ok : checkTreeNode 12 85 13 [1,5,12,4,0,7,9,0,3,8,2] [] [] t176817 = true := by
  decide +kernel
def t176816 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176816_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,9,0,3,8,2] [12] [] t176816 = true := by
  decide +kernel
def t176815 : CertTree := (.advance 8 10 t196829)
theorem t176815_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,8,0,3,10,2] [] [] t176815 = true := by
  dsimp only [t176815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196829_ok]
  decide +kernel
def t143585 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t143585_ok : checkTreeNode 12 85 12 [1,5,0,4,0,0,8,11,3,7,2] [] [] t143585 = true := by
  decide +kernel
def t143584 : CertTree := (.advance 8 11 t176827)
theorem t143584_ok : checkTreeNode 12 85 12 [1,5,0,4,0,11,8,0,3,7,2] [] [] t143584 = true := by
  dsimp only [t143584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176827_ok]
  decide +kernel
def t143583 : CertTree := (.advance 8 11 t176826)
theorem t143583_ok : checkTreeNode 12 85 12 [1,5,0,4,11,0,8,0,3,7,2] [] [] t143583 = true := by
  dsimp only [t143583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176826_ok]
  decide +kernel
def t143582 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t143582_ok : checkTreeNode 12 85 12 [1,5,11,4,0,0,8,0,3,7,2] [] [] t143582 = true := by
  decide +kernel
def t143581 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t143581_ok : checkTreeNode 12 85 12 [1,5,0,4,0,0,8,0,3,7,2] [11] [] t143581 = true := by
  decide +kernel
def t143580 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t143580_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,0,11,3,7,2] [] [] t143580 = true := by
  decide +kernel
def t143579 : CertTree := (.advance 8 11 t176825)
theorem t143579_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,11,0,3,7,2] [] [] t143579 = true := by
  dsimp only [t143579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176825_ok]
  decide +kernel
def t143578 : CertTree := (.advance 8 11 t176824)
theorem t143578_ok : checkTreeNode 12 85 12 [1,5,0,4,11,8,0,0,3,7,2] [] [] t143578 = true := by
  dsimp only [t143578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176824_ok]
  decide +kernel
def t143577 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t143577_ok : checkTreeNode 12 85 12 [1,5,11,4,0,8,0,0,3,7,2] [] [] t143577 = true := by
  decide +kernel
def t143576 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t143576_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,0,0,3,7,2] [11] [] t143576 = true := by
  decide +kernel
def t143575 : CertTree := (.conflictDup 3 5 9 11)
theorem t143575_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,0,7,3,11,2] [] [] t143575 = true := by
  decide +kernel
def t143574 : CertTree := (.conflictDup 3 6 6 9)
theorem t143574_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,11,7,3,0,2] [] [] t143574 = true := by
  decide +kernel
def t143573 : CertTree := (.conflictDup 0 3 4 6)
theorem t143573_ok : checkTreeNode 12 85 12 [1,5,11,4,9,8,0,7,3,0,2] [] [] t143573 = true := by
  decide +kernel
def t143572 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143572_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,0,7,3,0,2] [11] [] t143572 = true := by
  decide +kernel
def t143571 : CertTree := (.conflictDup 3 6 7 10)
theorem t143571_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,0,7,3,11,2] [] [] t143571 = true := by
  decide +kernel
def t143570 : CertTree := (.conflictDup 3 6 6 9)
theorem t143570_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,11,7,3,0,2] [] [] t143570 = true := by
  decide +kernel
def t143569 : CertTree := (.conflictDup 0 3 4 6)
theorem t143569_ok : checkTreeNode 12 85 12 [1,5,11,4,8,9,0,7,3,0,2] [] [] t143569 = true := by
  decide +kernel
def t143568 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143568_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,0,7,3,0,2] [11] [] t143568 = true := by
  decide +kernel
def t143567 : CertTree := (.branch false t176820 [(2,t176821),(4,t176822),(7,t176823)])
theorem t143567_ok : checkTreeNode 12 85 12 [1,5,0,4,0,9,7,0,3,8,2] [] [] t143567 = true := by
  dsimp only [t143567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176820_ok,t176821_ok,t176822_ok,t176823_ok]
  decide +kernel
def t143566 : CertTree := (.branch false t176816 [(2,t176817),(4,t176818),(7,t176819)])
theorem t143566_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,9,0,3,8,2] [] [] t143566 = true := by
  dsimp only [t143566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176816_ok,t176817_ok,t176818_ok,t176819_ok]
  decide +kernel
def t143565 : CertTree := (.advance 9 11 t176815)
theorem t143565_ok : checkTreeNode 12 85 12 [1,5,0,4,7,9,8,0,3,10,2] [] [] t143565 = true := by
  dsimp only [t143565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176815_ok]
  decide +kernel
def t104429 : CertTree := (.branch false t143581 [(2,t143582),(4,t143583),(5,t143584),(7,t143585)])
theorem t104429_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,8,0,3,7,2] [] [] t104429 = true := by
  dsimp only [t104429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143581_ok,t143582_ok,t143583_ok,t143584_ok,t143585_ok]
  decide +kernel
def t104428 : CertTree := (.branch false t143576 [(2,t143577),(4,t143578),(6,t143579),(7,t143580)])
theorem t104428_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,0,0,3,7,2] [] [] t104428 = true := by
  dsimp only [t104428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143576_ok,t143577_ok,t143578_ok,t143579_ok,t143580_ok]
  decide +kernel
def t104427 : CertTree := (.branch false t143572 [(2,t143573),(6,t143574),(9,t143575)])
theorem t104427_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,0,7,3,0,2] [] [] t104427 = true := by
  dsimp only [t104427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143572_ok,t143573_ok,t143574_ok,t143575_ok]
  decide +kernel
def t104426 : CertTree := (.branch false t143568 [(2,t143569),(6,t143570),(9,t143571)])
theorem t104426_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,0,7,3,0,2] [] [] t104426 = true := by
  dsimp only [t104426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143568_ok,t143569_ok,t143570_ok,t143571_ok]
  decide +kernel
def t104425 : CertTree := (.advance 8 10 t143567)
theorem t104425_ok : checkTreeNode 12 85 11 [1,5,0,4,0,9,7,0,3,8,2] [] [] t104425 = true := by
  dsimp only [t104425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143567_ok]
  decide +kernel
def t104424 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t104424_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,7,10,3,9,2] [] [] t104424 = true := by
  decide +kernel
def t104423 : CertTree := (.conflictDup 3 5 8 11)
theorem t104423_ok : checkTreeNode 12 85 11 [1,5,0,4,10,8,7,0,3,9,2] [] [] t104423 = true := by
  decide +kernel
def t104422 : CertTree := (.conflictDup 2 4 8 11)
theorem t104422_ok : checkTreeNode 12 85 11 [1,5,10,4,0,8,7,0,3,9,2] [] [] t104422 = true := by
  decide +kernel
def t104421 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104421_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,7,0,3,9,2] [10] [] t104421 = true := by
  decide +kernel
def t104420 : CertTree := (.conflictDup 5 7 8 11)
theorem t104420_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,7,0,3,10,2] [] [] t104420 = true := by
  decide +kernel
def t104419 : CertTree := (.conflictDup 3 5 7 9)
theorem t104419_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,7,10,3,0,2] [] [] t104419 = true := by
  decide +kernel
def t104418 : CertTree := (.conflictDup 1 3 5 7)
theorem t104418_ok : checkTreeNode 12 85 11 [1,5,10,4,9,8,7,0,3,0,2] [] [] t104418 = true := by
  decide +kernel
def t104417 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104417_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,7,0,3,0,2] [10] [] t104417 = true := by
  decide +kernel
def t104416 : CertTree := (.conflictDup 3 5 9 11)
theorem t104416_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,7,0,3,10,2] [] [] t104416 = true := by
  decide +kernel
def t104415 : CertTree := (.conflictDup 4 6 6 8)
theorem t104415_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,7,10,3,0,2] [] [] t104415 = true := by
  decide +kernel
def t104414 : CertTree := (.conflictDup 0 3 5 7)
theorem t104414_ok : checkTreeNode 12 85 11 [1,5,10,4,8,9,7,0,3,0,2] [] [] t104414 = true := by
  decide +kernel
def t104413 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104413_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,7,0,3,0,2] [10] [] t104413 = true := by
  decide +kernel
def t104412 : CertTree := (.advance 8 10 t143566)
theorem t104412_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,9,0,3,8,2] [] [] t104412 = true := by
  dsimp only [t104412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143566_ok]
  decide +kernel
def t104411 : CertTree := (.conflictDup 3 5 8 10)
theorem t104411_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,8,3,10,2] [] [] t104411 = true := by
  decide +kernel
def t104410 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104410_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,10,8,3,0,2] [] [] t104410 = true := by
  decide +kernel
def t104409 : CertTree := (.conflictDup 0 3 4 6)
theorem t104409_ok : checkTreeNode 12 85 11 [1,5,10,4,9,7,0,8,3,0,2] [] [] t104409 = true := by
  decide +kernel
def t104408 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104408_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,8,3,0,2] [10] [] t104408 = true := by
  decide +kernel
def t104407 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t104407_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,8,10,3,9,2] [] [] t104407 = true := by
  decide +kernel
def t104406 : CertTree := (.conflictDup 3 5 8 11)
theorem t104406_ok : checkTreeNode 12 85 11 [1,5,0,4,10,7,8,0,3,9,2] [] [] t104406 = true := by
  decide +kernel
def t104405 : CertTree := (.conflictDup 2 4 8 11)
theorem t104405_ok : checkTreeNode 12 85 11 [1,5,10,4,0,7,8,0,3,9,2] [] [] t104405 = true := by
  decide +kernel
def t104404 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104404_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,8,0,3,9,2] [10] [] t104404 = true := by
  decide +kernel
def t104403 : CertTree := (.conflictDup 5 7 8 11)
theorem t104403_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,8,0,3,10,2] [] [] t104403 = true := by
  decide +kernel
def t104402 : CertTree := (.conflictDup 3 5 7 9)
theorem t104402_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,8,10,3,0,2] [] [] t104402 = true := by
  decide +kernel
def t104401 : CertTree := (.conflictDup 1 3 5 7)
theorem t104401_ok : checkTreeNode 12 85 11 [1,5,10,4,9,7,8,0,3,0,2] [] [] t104401 = true := by
  decide +kernel
def t104400 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104400_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,8,0,3,0,2] [10] [] t104400 = true := by
  decide +kernel
def t104399 : CertTree := (.conflictDup 3 5 9 11)
theorem t104399_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,9,0,3,10,2] [] [] t104399 = true := by
  decide +kernel
def t104398 : CertTree := (.conflictDup 3 6 6 8)
theorem t104398_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,9,10,3,0,2] [] [] t104398 = true := by
  decide +kernel
def t104397 : CertTree := (.conflictDup 0 3 5 7)
theorem t104397_ok : checkTreeNode 12 85 11 [1,5,10,4,8,7,9,0,3,0,2] [] [] t104397 = true := by
  decide +kernel
def t104396 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104396_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,9,0,3,0,2] [10] [] t104396 = true := by
  decide +kernel
def t104395 : CertTree := (.advance 3 5 t143565)
theorem t104395_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,8,0,3,10,2] [] [] t104395 = true := by
  dsimp only [t104395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143565_ok]
  decide +kernel
def t104394 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104394_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,8,10,3,0,2] [] [] t104394 = true := by
  decide +kernel
def t104393 : CertTree := (.conflictDup 0 3 4 6)
theorem t104393_ok : checkTreeNode 12 85 11 [1,5,10,4,7,9,8,0,3,0,2] [] [] t104393 = true := by
  decide +kernel
def t104392 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104392_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,8,0,3,0,2] [10] [] t104392 = true := by
  decide +kernel
def t104391 : CertTree := (.conflictDup 7 9 9 11)
theorem t104391_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,0,9,3,10,2] [] [] t104391 = true := by
  decide +kernel
def t104390 : CertTree := (.conflictDup 3 6 6 8)
theorem t104390_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,10,9,3,0,2] [] [] t104390 = true := by
  decide +kernel
def t104389 : CertTree := (.conflictDup 1 3 4 6)
theorem t104389_ok : checkTreeNode 12 85 11 [1,5,10,4,7,8,0,9,3,0,2] [] [] t104389 = true := by
  decide +kernel
def t104388 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104388_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,0,9,3,0,2] [10] [] t104388 = true := by
  decide +kernel
def t104387 : CertTree := (.conflictDup 4 6 8 11)
theorem t104387_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,9,0,3,10,2] [] [] t104387 = true := by
  decide +kernel
def t104386 : CertTree := (.conflictDup 3 6 6 8)
theorem t104386_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,9,10,3,0,2] [] [] t104386 = true := by
  decide +kernel
def t104385 : CertTree := (.conflictDup 1 3 4 6)
theorem t104385_ok : checkTreeNode 12 85 11 [1,5,10,4,7,8,9,0,3,0,2] [] [] t104385 = true := by
  decide +kernel
def t104384 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104384_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,9,0,3,0,2] [10] [] t104384 = true := by
  decide +kernel
def t66555 : CertTree := (.advance 8 10 t104429)
theorem t66555_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,8,0,3,7,2] [] [] t66555 = true := by
  dsimp only [t66555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104429_ok]
  decide +kernel
def t66554 : CertTree := (.advance 8 10 t104428)
theorem t66554_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,0,3,7,2] [] [] t66554 = true := by
  dsimp only [t66554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104428_ok]
  decide +kernel
def t66553 : CertTree := (.dual 5 [(1,p 0x131ce61a314824418818c2),(1,p 0x739c294a)] [])
theorem t66553_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,7,3,9,2] [] [] t66553 = true := by
  decide +kernel
def t66552 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66552_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,9,7,3,0,2] [] [] t66552 = true := by
  decide +kernel
def t66551 : CertTree := (.advance 7 9 t104427)
theorem t66551_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,0,7,3,0,2] [] [] t66551 = true := by
  dsimp only [t66551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104427_ok]
  decide +kernel
def t66550 : CertTree := (.dual 9998 [(222,p 0xb96a48b520b9273111ca40c51852882942),(111,p 0x2e5a922d482641cc3c72902946),(889,p 0x2e5a922d482641cc3c62902946),(111,p 0x2e5a9229482639cc3c62902946),(389,p 0xb96a48f1ce6162948),(111,p 0xa52839ce)] [])
theorem t66550_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,0,7,3,0,2] [] [] t66550 = true := by
  decide +kernel
def t66549 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66549_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,7,3,0,2] [9] [] t66549 = true := by
  decide +kernel
def t66548 : CertTree := (.conflictDup 3 5 8 10)
theorem t66548_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,0,7,3,9,2] [] [] t66548 = true := by
  decide +kernel
def t66547 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66547_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,9,7,3,0,2] [] [] t66547 = true := by
  decide +kernel
def t66546 : CertTree := (.advance 7 9 t104426)
theorem t66546_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,0,7,3,0,2] [] [] t66546 = true := by
  dsimp only [t66546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104426_ok]
  decide +kernel
def t66545 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t66545_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,0,7,3,0,2] [] [] t66545 = true := by
  decide +kernel
def t66544 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t66544_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,0,7,3,0,2] [9] [] t66544 = true := by
  decide +kernel
def t66543 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66543_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,7,9,3,8,2] [] [] t66543 = true := by
  decide +kernel
def t66542 : CertTree := (.advance 9 11 t104425)
theorem t66542_ok : checkTreeNode 12 85 10 [1,5,0,4,0,9,7,0,3,8,2] [] [] t66542 = true := by
  dsimp only [t66542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104425_ok]
  decide +kernel
def t66541 : CertTree := (.conflictDup 3 5 8 11)
theorem t66541_ok : checkTreeNode 12 85 10 [1,5,0,4,9,0,7,0,3,8,2] [] [] t66541 = true := by
  decide +kernel
def t66540 : CertTree := (.conflictDup 2 4 8 11)
theorem t66540_ok : checkTreeNode 12 85 10 [1,5,9,4,0,0,7,0,3,8,2] [] [] t66540 = true := by
  decide +kernel
def t66539 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t66539_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,7,0,3,8,2] [9] [] t66539 = true := by
  decide +kernel
def t66538 : CertTree := (.branch false t104421 [(2,t104422),(4,t104423),(7,t104424)])
theorem t66538_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,0,3,9,2] [] [] t66538 = true := by
  dsimp only [t66538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104421_ok,t104422_ok,t104423_ok,t104424_ok]
  decide +kernel
def t66537 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66537_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,9,3,0,2] [] [] t66537 = true := by
  decide +kernel
def t66536 : CertTree := (.branch false t104417 [(2,t104418),(7,t104419),(9,t104420)])
theorem t66536_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,7,0,3,0,2] [] [] t66536 = true := by
  dsimp only [t66536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104417_ok,t104418_ok,t104419_ok,t104420_ok]
  decide +kernel
def t66535 : CertTree := (.conflictDup 0 3 5 7)
theorem t66535_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,7,0,3,0,2] [] [] t66535 = true := by
  decide +kernel
def t66534 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66534_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,0,3,0,2] [9] [] t66534 = true := by
  decide +kernel
def t66533 : CertTree := (.conflictDup 3 5 8 10)
theorem t66533_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,7,0,3,9,2] [] [] t66533 = true := by
  decide +kernel
def t66532 : CertTree := (.conflictDup 3 5 7 9)
theorem t66532_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,7,9,3,0,2] [] [] t66532 = true := by
  decide +kernel
def t66531 : CertTree := (.branch false t104413 [(2,t104414),(7,t104415),(9,t104416)])
theorem t66531_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,7,0,3,0,2] [] [] t66531 = true := by
  dsimp only [t66531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104413_ok,t104414_ok,t104415_ok,t104416_ok]
  decide +kernel
def t66530 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66530_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,7,0,3,0,2] [] [] t66530 = true := by
  decide +kernel
def t66529 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66529_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,7,0,3,0,2] [9] [] t66529 = true := by
  decide +kernel
def t66528 : CertTree := (.dual 5 [(1,p 0x131ce61a314824418818c2),(1,p 0x739c294a)] [])
theorem t66528_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,9,3,8,2] [] [] t66528 = true := by
  decide +kernel
def t66527 : CertTree := (.advance 9 11 t104412)
theorem t66527_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,9,0,3,8,2] [] [] t66527 = true := by
  dsimp only [t66527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104412_ok]
  decide +kernel
def t66526 : CertTree := (.conflictDup 3 5 8 11)
theorem t66526_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,0,0,3,8,2] [] [] t66526 = true := by
  decide +kernel
def t66525 : CertTree := (.conflictDup 2 4 8 11)
theorem t66525_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,0,0,3,8,2] [] [] t66525 = true := by
  decide +kernel
def t66524 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t66524_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,0,3,8,2] [9] [] t66524 = true := by
  decide +kernel
def t66523 : CertTree := (.conflictDup 7 9 9 11)
theorem t66523_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,8,3,9,2] [] [] t66523 = true := by
  decide +kernel
def t66522 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66522_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,9,8,3,0,2] [] [] t66522 = true := by
  decide +kernel
def t66521 : CertTree := (.branch false t104408 [(2,t104409),(6,t104410),(9,t104411)])
theorem t66521_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,0,8,3,0,2] [] [] t66521 = true := by
  dsimp only [t66521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104408_ok,t104409_ok,t104410_ok,t104411_ok]
  decide +kernel
def t66520 : CertTree := (.dual 9998 [(222,p 0xb96a48b520b9273111ca40c51852882942),(111,p 0x2e5a922d482641cc3c72902946),(889,p 0x2e5a922d482641cc3c62902946),(111,p 0x2e5a9229482639cc3c62902946),(389,p 0xb96a48f1ce6162948),(111,p 0xa52839ce)] [])
theorem t66520_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,0,8,3,0,2] [] [] t66520 = true := by
  decide +kernel
def t66519 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66519_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,8,3,0,2] [9] [] t66519 = true := by
  decide +kernel
def t66518 : CertTree := (.branch false t104404 [(2,t104405),(4,t104406),(7,t104407)])
theorem t66518_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,0,3,9,2] [] [] t66518 = true := by
  dsimp only [t66518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104404_ok,t104405_ok,t104406_ok,t104407_ok]
  decide +kernel
def t66517 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66517_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,9,3,0,2] [] [] t66517 = true := by
  decide +kernel
def t66516 : CertTree := (.branch false t104400 [(2,t104401),(7,t104402),(9,t104403)])
theorem t66516_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,8,0,3,0,2] [] [] t66516 = true := by
  dsimp only [t66516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104400_ok,t104401_ok,t104402_ok,t104403_ok]
  decide +kernel
def t66515 : CertTree := (.conflictDup 0 3 5 7)
theorem t66515_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,8,0,3,0,2] [] [] t66515 = true := by
  decide +kernel
def t66514 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66514_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,0,3,0,2] [9] [] t66514 = true := by
  decide +kernel
def t66513 : CertTree := (.conflictDup 3 5 8 10)
theorem t66513_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,0,3,9,2] [] [] t66513 = true := by
  decide +kernel
def t66512 : CertTree := (.conflictDup 3 5 7 9)
theorem t66512_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,9,3,0,2] [] [] t66512 = true := by
  decide +kernel
def t66511 : CertTree := (.branch false t104396 [(2,t104397),(7,t104398),(9,t104399)])
theorem t66511_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,9,0,3,0,2] [] [] t66511 = true := by
  dsimp only [t66511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104396_ok,t104397_ok,t104398_ok,t104399_ok]
  decide +kernel
def t66510 : CertTree := (.conflictDup 0 3 4 6)
theorem t66510_ok : checkTreeNode 12 85 10 [1,5,9,4,8,7,0,0,3,0,2] [] [] t66510 = true := by
  decide +kernel
def t66509 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66509_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,0,3,0,2] [9] [] t66509 = true := by
  decide +kernel
def t66508 : CertTree := (.conflictDup 3 5 9 11)
theorem t66508_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,8,0,3,9,2] [] [] t66508 = true := by
  decide +kernel
def t66507 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66507_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,8,9,3,0,2] [] [] t66507 = true := by
  decide +kernel
def t66506 : CertTree := (.branch false t104392 [(2,t104393),(7,t104394),(9,t104395)])
theorem t66506_ok : checkTreeNode 12 85 10 [1,5,0,4,7,9,8,0,3,0,2] [] [] t66506 = true := by
  dsimp only [t66506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104392_ok,t104393_ok,t104394_ok,t104395_ok]
  decide +kernel
def t66505 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66505_ok : checkTreeNode 12 85 10 [1,5,9,4,7,0,8,0,3,0,2] [] [] t66505 = true := by
  decide +kernel
def t66504 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66504_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,8,0,3,0,2] [9] [] t66504 = true := by
  decide +kernel
def t66503 : CertTree := (.conflictDup 3 5 9 11)
theorem t66503_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,0,3,9,2] [] [] t66503 = true := by
  decide +kernel
def t66502 : CertTree := (.branch false t104388 [(2,t104389),(6,t104390),(9,t104391)])
theorem t66502_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,9,3,0,2] [] [] t66502 = true := by
  dsimp only [t66502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104388_ok,t104389_ok,t104390_ok,t104391_ok]
  decide +kernel
def t66501 : CertTree := (.branch false t104384 [(2,t104385),(7,t104386),(9,t104387)])
theorem t66501_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,9,0,3,0,2] [] [] t66501 = true := by
  dsimp only [t66501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104384_ok,t104385_ok,t104386_ok,t104387_ok]
  decide +kernel
def t66500 : CertTree := (.conflictDup 0 3 4 6)
theorem t66500_ok : checkTreeNode 12 85 10 [1,5,9,4,7,8,0,0,3,0,2] [] [] t66500 = true := by
  decide +kernel
def t66499 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66499_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,0,3,0,2] [9] [] t66499 = true := by
  decide +kernel
def t35774 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t35774_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,8,3,7,2] [] [] t35774 = true := by
  decide +kernel
def t35773 : CertTree := (.advance 9 11 t66555)
theorem t35773_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,8,0,3,7,2] [] [] t35773 = true := by
  dsimp only [t35773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66555_ok]
  decide +kernel
def t35772 : CertTree := (.advance 9 11 t66554)
theorem t35772_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,0,0,3,7,2] [] [] t35772 = true := by
  dsimp only [t35772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66554_ok]
  decide +kernel
def t35771 : CertTree := (.conflictDup 3 5 8 11)
theorem t35771_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,0,0,3,7,2] [] [] t35771 = true := by
  decide +kernel
def t35770 : CertTree := (.conflictDup 2 4 8 11)
theorem t35770_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,0,0,3,7,2] [] [] t35770 = true := by
  decide +kernel
def t35769 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t35769_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,0,3,7,2] [8] [] t35769 = true := by
  decide +kernel
def t35768 : CertTree := (.conflictDup 7 9 9 11)
theorem t35768_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,7,3,8,2] [] [] t35768 = true := by
  decide +kernel
def t35767 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35767_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,8,7,3,0,2] [] [] t35767 = true := by
  decide +kernel
def t35766 : CertTree := (.branch false t66549 [(2,t66550),(4,t66551),(6,t66552),(9,t66553)])
theorem t35766_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,0,7,3,0,2] [] [] t35766 = true := by
  dsimp only [t35766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66549_ok,t66550_ok,t66551_ok,t66552_ok,t66553_ok]
  decide +kernel
def t35765 : CertTree := (.branch false t66544 [(2,t66545),(5,t66546),(6,t66547),(9,t66548)])
theorem t35765_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,0,7,3,0,2] [] [] t35765 = true := by
  dsimp only [t35765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66544_ok,t66545_ok,t66546_ok,t66547_ok,t66548_ok]
  decide +kernel
def t35764 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t35764_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,0,7,3,0,2] [] [] t35764 = true := by
  decide +kernel
def t35763 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t35763_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,7,3,0,2] [8] [] t35763 = true := by
  decide +kernel
def t35762 : CertTree := (.branch false t66539 [(2,t66540),(4,t66541),(5,t66542),(7,t66543)])
theorem t35762_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,0,3,8,2] [] [] t35762 = true := by
  dsimp only [t35762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66539_ok,t66540_ok,t66541_ok,t66542_ok,t66543_ok]
  decide +kernel
def t35761 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35761_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,8,3,0,2] [] [] t35761 = true := by
  decide +kernel
def t35760 : CertTree := (.branch false t66534 [(2,t66535),(4,t66536),(7,t66537),(9,t66538)])
theorem t35760_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,7,0,3,0,2] [] [] t35760 = true := by
  dsimp only [t35760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66534_ok,t66535_ok,t66536_ok,t66537_ok,t66538_ok]
  decide +kernel
def t35759 : CertTree := (.branch false t66529 [(2,t66530),(5,t66531),(7,t66532),(9,t66533)])
theorem t35759_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,7,0,3,0,2] [] [] t35759 = true := by
  dsimp only [t35759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66529_ok,t66530_ok,t66531_ok,t66532_ok,t66533_ok]
  decide +kernel
def t35758 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35758_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,7,0,3,0,2] [] [] t35758 = true := by
  decide +kernel
def t35757 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t35757_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,0,3,0,2] [8] [] t35757 = true := by
  decide +kernel
def t35756 : CertTree := (.branch false t66524 [(2,t66525),(4,t66526),(6,t66527),(7,t66528)])
theorem t35756_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,0,3,8,2] [] [] t35756 = true := by
  dsimp only [t35756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66524_ok,t66525_ok,t66526_ok,t66527_ok,t66528_ok]
  decide +kernel
def t35755 : CertTree := (.branch false t66519 [(2,t66520),(4,t66521),(6,t66522),(9,t66523)])
theorem t35755_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,8,3,0,2] [] [] t35755 = true := by
  dsimp only [t35755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66519_ok,t66520_ok,t66521_ok,t66522_ok,t66523_ok]
  decide +kernel
def t35754 : CertTree := (.branch false t66514 [(2,t66515),(4,t66516),(7,t66517),(9,t66518)])
theorem t35754_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,8,0,3,0,2] [] [] t35754 = true := by
  dsimp only [t35754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66514_ok,t66515_ok,t66516_ok,t66517_ok,t66518_ok]
  decide +kernel
def t35753 : CertTree := (.branch false t66509 [(2,t66510),(6,t66511),(7,t66512),(9,t66513)])
theorem t35753_ok : checkTreeNode 12 85 9 [1,5,0,4,8,7,0,0,3,0,2] [] [] t35753 = true := by
  dsimp only [t35753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66509_ok,t66510_ok,t66511_ok,t66512_ok,t66513_ok]
  decide +kernel
def t35752 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35752_ok : checkTreeNode 12 85 9 [1,5,8,4,0,7,0,0,3,0,2] [] [] t35752 = true := by
  decide +kernel
def t35751 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t35751_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,0,3,0,2] [8] [] t35751 = true := by
  decide +kernel
def t35750 : CertTree := (.conflictDup 3 5 8 10)
theorem t35750_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,0,3,8,2] [] [] t35750 = true := by
  decide +kernel
def t35749 : CertTree := (.conflictDup 3 5 7 9)
theorem t35749_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,8,3,0,2] [] [] t35749 = true := by
  decide +kernel
def t35748 : CertTree := (.branch false t66504 [(2,t66505),(5,t66506),(7,t66507),(9,t66508)])
theorem t35748_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,8,0,3,0,2] [] [] t35748 = true := by
  dsimp only [t35748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66504_ok,t66505_ok,t66506_ok,t66507_ok,t66508_ok]
  decide +kernel
def t35747 : CertTree := (.branch false t66499 [(2,t66500),(6,t66501),(7,t66502),(9,t66503)])
theorem t35747_ok : checkTreeNode 12 85 9 [1,5,0,4,7,8,0,0,3,0,2] [] [] t35747 = true := by
  dsimp only [t35747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66499_ok,t66500_ok,t66501_ok,t66502_ok,t66503_ok]
  decide +kernel
def t35746 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35746_ok : checkTreeNode 12 85 9 [1,5,8,4,7,0,0,0,3,0,2] [] [] t35746 = true := by
  decide +kernel
def t35745 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t35745_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,0,3,0,2] [8] [] t35745 = true := by
  decide +kernel
def t18081 : CertTree := (.branch false t35769 [(2,t35770),(4,t35771),(5,t35772),(6,t35773),(7,t35774)])
theorem t18081_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,0,3,7,2] [] [] t18081 = true := by
  dsimp only [t18081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35769_ok,t35770_ok,t35771_ok,t35772_ok,t35773_ok,t35774_ok]
  decide +kernel
def t18080 : CertTree := (.branch false t35763 [(2,t35764),(4,t35765),(5,t35766),(6,t35767),(9,t35768)])
theorem t18080_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,7,3,0,2] [] [] t18080 = true := by
  dsimp only [t18080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35763_ok,t35764_ok,t35765_ok,t35766_ok,t35767_ok,t35768_ok]
  decide +kernel
def t18079 : CertTree := (.branch false t35757 [(2,t35758),(4,t35759),(5,t35760),(7,t35761),(9,t35762)])
theorem t18079_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,7,0,3,0,2] [] [] t18079 = true := by
  dsimp only [t18079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35757_ok,t35758_ok,t35759_ok,t35760_ok,t35761_ok,t35762_ok]
  decide +kernel
def t18078 : CertTree := (.branch false t35751 [(2,t35752),(4,t35753),(6,t35754),(7,t35755),(9,t35756)])
theorem t18078_ok : checkTreeNode 12 85 8 [1,5,0,4,0,7,0,0,3,0,2] [] [] t18078 = true := by
  dsimp only [t18078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35751_ok,t35752_ok,t35753_ok,t35754_ok,t35755_ok,t35756_ok]
  decide +kernel
def t18077 : CertTree := (.branch false t35745 [(2,t35746),(5,t35747),(6,t35748),(7,t35749),(9,t35750)])
theorem t18077_ok : checkTreeNode 12 85 8 [1,5,0,4,7,0,0,0,3,0,2] [] [] t18077 = true := by
  dsimp only [t18077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35745_ok,t35746_ok,t35747_ok,t35748_ok,t35749_ok,t35750_ok]
  decide +kernel
def t18076 : CertTree := (.dual 10002 [(556,p 0x2e5a925d34cf18a40c51852882942),(1111,p 0x5cb5249a679a2948),(555,p 0x5cb5248a279a2948)] [])
theorem t18076_ok : checkTreeNode 12 85 8 [1,5,7,4,0,0,0,0,3,0,2] [] [] t18076 = true := by
  decide +kernel
def t18075 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t18075_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,0,3,0,2] [7] [] t18075 = true := by
  decide +kernel
def t8453 : CertTree := (.branch false t18075 [(2,t18076),(4,t18077),(5,t18078),(6,t18079),(7,t18080),(9,t18081)])
theorem t8453_ok : checkTreeNode 12 85 7 [1,5,0,4,0,0,0,0,3,0,2] [] [] t8453 = true := by
  dsimp only [t8453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18075_ok,t18076_ok,t18077_ok,t18078_ok,t18079_ok,t18080_ok,t18081_ok]
  decide +kernel
def t3192 : CertTree := (.dual 10002 [(294,p 0x5cb524bae99e39481ca3162882),(294,p 0x5cb524ba689e314818a3122082),(588,p 0x5cb524ba689e314814a3122082),(295,p 0x5cb5249a279a294814a3122082),(294,p 0xb96a48f1cc60a1082)] [])
theorem t3192_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,0,0,3,0,2] [] [] t3192 = true := by
  decide +kernel
def t3191 : CertTree := (.advance 0 2 t8453)
theorem t3191_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,0,0,3,0,2] [] [] t3191 = true := by
  dsimp only [t3191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8453_ok]
  decide +kernel
end Pure12L85
