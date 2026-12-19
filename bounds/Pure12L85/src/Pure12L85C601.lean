import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210719 : CertTree := (.conflictDup 6 8 9 11)
theorem t210719_ok : checkTreeNode 12 85 17 [1,4,7,0,9,6,8,10,3,16,2] [] [] t210719 = true := by
  decide +kernel
def t210718 : CertTree := (.conflictDup 1 4 5 9)
theorem t210718_ok : checkTreeNode 12 85 17 [1,4,7,16,9,6,8,10,3,0,2] [] [] t210718 = true := by
  decide +kernel
def t210717 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t210717_ok : checkTreeNode 12 85 17 [1,4,7,0,9,6,8,10,3,0,2] [16] [] t210717 = true := by
  decide +kernel
def t210716 : CertTree := (.conflictDup 6 8 8 10)
theorem t210716_ok : checkTreeNode 12 85 17 [1,4,7,0,8,6,9,10,3,16,2] [] [] t210716 = true := by
  decide +kernel
def t210715 : CertTree := (.conflictDup 0 4 5 9)
theorem t210715_ok : checkTreeNode 12 85 17 [1,4,7,16,8,6,9,10,3,0,2] [] [] t210715 = true := by
  decide +kernel
def t210714 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t210714_ok : checkTreeNode 12 85 17 [1,4,7,0,8,6,9,10,3,0,2] [16] [] t210714 = true := by
  decide +kernel
def t209709 : CertTree := (.conflictDup 2 4 7 10)
theorem t209709_ok : checkTreeNode 12 85 16 [1,4,15,8,14,6,11,13,3,7,2] [] [] t209709 = true := by
  decide +kernel
def t209708 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209708_ok : checkTreeNode 12 85 16 [1,4,0,8,14,6,11,13,3,7,2] [15] [] t209708 = true := by
  decide +kernel
def t209707 : CertTree := (.conflictDup 3 5 7 9)
theorem t209707_ok : checkTreeNode 12 85 16 [1,4,0,8,10,6,7,15,3,9,2] [] [] t209707 = true := by
  decide +kernel
def t209706 : CertTree := (.conflictDup 2 4 4 7)
theorem t209706_ok : checkTreeNode 12 85 16 [1,4,15,8,10,6,7,0,3,9,2] [] [] t209706 = true := by
  decide +kernel
def t209705 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209705_ok : checkTreeNode 12 85 16 [1,4,0,8,10,6,7,0,3,9,2] [15] [] t209705 = true := by
  decide +kernel
def t209704 : CertTree := (.branch false t210717 [(3,t210718),(9,t210719)])
theorem t209704_ok : checkTreeNode 12 85 16 [1,4,7,0,9,6,8,10,3,0,2] [] [] t209704 = true := by
  dsimp only [t209704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210717_ok,t210718_ok,t210719_ok]
  decide +kernel
def t209703 : CertTree := (.branch false t210714 [(3,t210715),(9,t210716)])
theorem t209703_ok : checkTreeNode 12 85 16 [1,4,7,0,8,6,9,10,3,0,2] [] [] t209703 = true := by
  dsimp only [t209703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210714_ok,t210715_ok,t210716_ok]
  decide +kernel
def t206190 : CertTree := (.branch false t209708 [(2,t209709)])
theorem t206190_ok : checkTreeNode 12 85 15 [1,4,0,8,14,6,11,13,3,7,2] [] [] t206190 = true := by
  dsimp only [t206190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209708_ok,t209709_ok]
  decide +kernel
def t206189 : CertTree := (.conflictDup 0 4 6 9)
theorem t206189_ok : checkTreeNode 12 85 15 [1,4,14,8,0,6,11,13,3,7,2] [] [] t206189 = true := by
  decide +kernel
def t206188 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206188_ok : checkTreeNode 12 85 15 [1,4,0,8,0,6,11,13,3,7,2] [14] [] t206188 = true := by
  decide +kernel
def t206187 : CertTree := (.conflictDup 5 7 7 9)
theorem t206187_ok : checkTreeNode 12 85 15 [1,4,0,8,13,6,11,14,3,7,2] [] [] t206187 = true := by
  decide +kernel
def t206186 : CertTree := (.conflictDup 0 3 4 6)
theorem t206186_ok : checkTreeNode 12 85 15 [1,4,14,8,13,6,11,0,3,7,2] [] [] t206186 = true := by
  decide +kernel
def t206185 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206185_ok : checkTreeNode 12 85 15 [1,4,0,8,13,6,11,0,3,7,2] [14] [] t206185 = true := by
  decide +kernel
def t206184 : CertTree := (.branch false t209705 [(2,t209706),(7,t209707)])
theorem t206184_ok : checkTreeNode 12 85 15 [1,4,0,8,10,6,7,0,3,9,2] [] [] t206184 = true := by
  dsimp only [t206184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209705_ok,t209706_ok,t209707_ok]
  decide +kernel
def t206183 : CertTree := (.conflictDup 4 7 7 11)
theorem t206183_ok : checkTreeNode 12 85 15 [1,4,0,7,12,6,9,14,3,8,2] [] [] t206183 = true := by
  decide +kernel
def t206182 : CertTree := (.conflictDup 1 3 4 6)
theorem t206182_ok : checkTreeNode 12 85 15 [1,4,14,7,12,6,9,0,3,8,2] [] [] t206182 = true := by
  decide +kernel
def t206181 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206181_ok : checkTreeNode 12 85 15 [1,4,0,7,12,6,9,0,3,8,2] [14] [] t206181 = true := by
  decide +kernel
def t206180 : CertTree := (.conflictDup 0 3 7 9)
theorem t206180_ok : checkTreeNode 12 85 15 [1,4,12,7,0,6,9,14,3,8,2] [] [] t206180 = true := by
  decide +kernel
def t206179 : CertTree := (.dual 2 [(1,p 0x4a10)] [])
theorem t206179_ok : checkTreeNode 12 85 15 [1,4,12,7,14,6,9,0,3,8,2] [] [] t206179 = true := by
  decide +kernel
def t206178 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206178_ok : checkTreeNode 12 85 15 [1,4,12,7,0,6,9,0,3,8,2] [14] [] t206178 = true := by
  decide +kernel
def t206177 : CertTree := (.conflictDup 4 7 7 11)
theorem t206177_ok : checkTreeNode 12 85 15 [1,4,0,7,9,6,12,14,3,8,2] [] [] t206177 = true := by
  decide +kernel
def t206176 : CertTree := (.conflictDup 1 3 5 7)
theorem t206176_ok : checkTreeNode 12 85 15 [1,4,14,7,9,6,12,0,3,8,2] [] [] t206176 = true := by
  decide +kernel
def t206175 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206175_ok : checkTreeNode 12 85 15 [1,4,0,7,9,6,12,0,3,8,2] [14] [] t206175 = true := by
  decide +kernel
def t206174 : CertTree := (.advance 4 6 t209704)
theorem t206174_ok : checkTreeNode 12 85 15 [1,4,7,0,9,6,8,10,3,0,2] [] [] t206174 = true := by
  dsimp only [t206174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209704_ok]
  decide +kernel
def t206173 : CertTree := (.advance 5 7 t209703)
theorem t206173_ok : checkTreeNode 12 85 15 [1,4,7,0,8,6,9,10,3,0,2] [] [] t206173 = true := by
  dsimp only [t206173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209703_ok]
  decide +kernel
def t196739 : CertTree := (.branch false t206188 [(2,t206189),(4,t206190)])
theorem t196739_ok : checkTreeNode 12 85 14 [1,4,0,8,0,6,11,13,3,7,2] [] [] t196739 = true := by
  dsimp only [t196739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206188_ok,t206189_ok,t206190_ok]
  decide +kernel
def t196738 : CertTree := (.branch false t206185 [(2,t206186),(7,t206187)])
theorem t196738_ok : checkTreeNode 12 85 14 [1,4,0,8,13,6,11,0,3,7,2] [] [] t196738 = true := by
  dsimp only [t196738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206185_ok,t206186_ok,t206187_ok]
  decide +kernel
def t196737 : CertTree := (.conflictDup 1 3 5 7)
theorem t196737_ok : checkTreeNode 12 85 14 [1,4,13,8,0,6,11,0,3,7,2] [] [] t196737 = true := by
  decide +kernel
def t196736 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196736_ok : checkTreeNode 12 85 14 [1,4,0,8,0,6,11,0,3,7,2] [13] [] t196736 = true := by
  decide +kernel
def t196735 : CertTree := (.conflictDup 3 6 7 11)
theorem t196735_ok : checkTreeNode 12 85 14 [1,4,0,8,11,6,0,13,3,7,2] [] [] t196735 = true := by
  decide +kernel
def t196734 : CertTree := (.conflictDup 3 5 5 7)
theorem t196734_ok : checkTreeNode 12 85 14 [1,4,0,8,11,6,13,0,3,7,2] [] [] t196734 = true := by
  decide +kernel
def t196733 : CertTree := (.conflictDup 1 3 4 6)
theorem t196733_ok : checkTreeNode 12 85 14 [1,4,13,8,11,6,0,0,3,7,2] [] [] t196733 = true := by
  decide +kernel
def t196732 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t196732_ok : checkTreeNode 12 85 14 [1,4,0,8,11,6,0,0,3,7,2] [13] [] t196732 = true := by
  decide +kernel
def t196731 : CertTree := (.advance 8 11 t206184)
theorem t196731_ok : checkTreeNode 12 85 14 [1,4,0,8,10,6,7,0,3,9,2] [] [] t196731 = true := by
  dsimp only [t196731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206184_ok]
  decide +kernel
def t196730 : CertTree := (.branch false t206181 [(2,t206182),(7,t206183)])
theorem t196730_ok : checkTreeNode 12 85 14 [1,4,0,7,12,6,9,0,3,8,2] [] [] t196730 = true := by
  dsimp only [t196730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206181_ok,t206182_ok,t206183_ok]
  decide +kernel
def t196729 : CertTree := (.branch false t206178 [(4,t206179),(7,t206180)])
theorem t196729_ok : checkTreeNode 12 85 14 [1,4,12,7,0,6,9,0,3,8,2] [] [] t196729 = true := by
  dsimp only [t196729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206178_ok,t206179_ok,t206180_ok]
  decide +kernel
def t196728 : CertTree := (.branch false t206175 [(2,t206176),(7,t206177)])
theorem t196728_ok : checkTreeNode 12 85 14 [1,4,0,7,9,6,12,0,3,8,2] [] [] t196728 = true := by
  dsimp only [t196728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206175_ok,t206176_ok,t206177_ok]
  decide +kernel
def t196727 : CertTree := (.advance 5 7 t206174)
theorem t196727_ok : checkTreeNode 12 85 14 [1,4,7,0,9,6,8,10,3,0,2] [] [] t196727 = true := by
  dsimp only [t196727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206174_ok]
  decide +kernel
def t196726 : CertTree := (.advance 4 6 t206173)
theorem t196726_ok : checkTreeNode 12 85 14 [1,4,7,0,8,6,9,10,3,0,2] [] [] t196726 = true := by
  dsimp only [t196726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206173_ok]
  decide +kernel
def t176666 : CertTree := (.branch false t196736 [(2,t196737),(4,t196738),(7,t196739)])
theorem t176666_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,11,0,3,7,2] [] [] t176666 = true := by
  dsimp only [t176666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196736_ok,t196737_ok,t196738_ok,t196739_ok]
  decide +kernel
def t176665 : CertTree := (.branch false t196732 [(2,t196733),(6,t196734),(7,t196735)])
theorem t176665_ok : checkTreeNode 12 85 13 [1,4,0,8,11,6,0,0,3,7,2] [] [] t176665 = true := by
  dsimp only [t176665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196732_ok,t196733_ok,t196734_ok,t196735_ok]
  decide +kernel
def t176664 : CertTree := (.advance 5 7 t196731)
theorem t176664_ok : checkTreeNode 12 85 13 [1,4,0,8,10,6,7,0,3,9,2] [] [] t176664 = true := by
  dsimp only [t176664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196731_ok]
  decide +kernel
def t176663 : CertTree := (.conflictDup 5 7 7 9)
theorem t176663_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,9,12,3,8,2] [] [] t176663 = true := by
  decide +kernel
def t176662 : CertTree := (.advance 8 11 t196730)
theorem t176662_ok : checkTreeNode 12 85 13 [1,4,0,7,12,6,9,0,3,8,2] [] [] t176662 = true := by
  dsimp only [t176662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196730_ok]
  decide +kernel
def t176661 : CertTree := (.advance 8 11 t196729)
theorem t176661_ok : checkTreeNode 12 85 13 [1,4,12,7,0,6,9,0,3,8,2] [] [] t176661 = true := by
  dsimp only [t176661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196729_ok]
  decide +kernel
def t176660 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176660_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,9,0,3,8,2] [12] [] t176660 = true := by
  decide +kernel
def t176659 : CertTree := (.conflictDup 4 6 7 9)
theorem t176659_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,0,12,3,8,2] [] [] t176659 = true := by
  decide +kernel
def t176658 : CertTree := (.advance 8 11 t196728)
theorem t176658_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,12,0,3,8,2] [] [] t176658 = true := by
  dsimp only [t176658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196728_ok]
  decide +kernel
def t176657 : CertTree := (.conflictDup 1 3 3 5)
theorem t176657_ok : checkTreeNode 12 85 13 [1,4,12,7,9,6,0,0,3,8,2] [] [] t176657 = true := by
  decide +kernel
def t176656 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t176656_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,0,0,3,8,2] [12] [] t176656 = true := by
  decide +kernel
def t176655 : CertTree := (.advance 7 9 t196727)
theorem t176655_ok : checkTreeNode 12 85 13 [1,4,7,0,9,6,8,10,3,0,2] [] [] t176655 = true := by
  dsimp only [t176655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196727_ok]
  decide +kernel
def t176654 : CertTree := (.advance 7 9 t196726)
theorem t176654_ok : checkTreeNode 12 85 13 [1,4,7,0,8,6,9,10,3,0,2] [] [] t176654 = true := by
  dsimp only [t176654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196726_ok]
  decide +kernel
def t143445 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t143445_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,0,11,3,7,2] [] [] t143445 = true := by
  decide +kernel
def t143444 : CertTree := (.advance 8 11 t176666)
theorem t143444_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,11,0,3,7,2] [] [] t143444 = true := by
  dsimp only [t143444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176666_ok]
  decide +kernel
def t143443 : CertTree := (.advance 8 11 t176665)
theorem t143443_ok : checkTreeNode 12 85 12 [1,4,0,8,11,6,0,0,3,7,2] [] [] t143443 = true := by
  dsimp only [t143443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176665_ok]
  decide +kernel
def t143442 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t143442_ok : checkTreeNode 12 85 12 [1,4,11,8,0,6,0,0,3,7,2] [] [] t143442 = true := by
  decide +kernel
def t143441 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t143441_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,0,0,3,7,2] [11] [] t143441 = true := by
  decide +kernel
def t143440 : CertTree := (.conflictDup 4 6 8 10)
theorem t143440_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,0,7,3,11,2] [] [] t143440 = true := by
  decide +kernel
def t143439 : CertTree := (.conflictDup 3 5 5 7)
theorem t143439_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,11,7,3,0,2] [] [] t143439 = true := by
  decide +kernel
def t143438 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c839839ca)] [])
theorem t143438_ok : checkTreeNode 12 85 12 [1,4,11,9,8,6,0,7,3,0,2] [] [] t143438 = true := by
  decide +kernel
def t143437 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143437_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,0,7,3,0,2] [11] [] t143437 = true := by
  decide +kernel
def t143436 : CertTree := (.conflictDup 3 6 7 11)
theorem t143436_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,0,7,3,11,2] [] [] t143436 = true := by
  decide +kernel
def t143435 : CertTree := (.conflictDup 3 5 5 7)
theorem t143435_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,11,7,3,0,2] [] [] t143435 = true := by
  decide +kernel
def t143434 : CertTree := (.conflictDup 1 3 4 6)
theorem t143434_ok : checkTreeNode 12 85 12 [1,4,11,8,9,6,0,7,3,0,2] [] [] t143434 = true := by
  decide +kernel
def t143433 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143433_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,0,7,3,0,2] [11] [] t143433 = true := by
  decide +kernel
def t143432 : CertTree := (.conflictDup 0 3 9 11)
theorem t143432_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,0,7,3,11,2] [] [] t143432 = true := by
  decide +kernel
def t143431 : CertTree := (.dual 6 [(1,p 0xb96a48b52068841842082102)] [])
theorem t143431_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,11,7,3,0,2] [] [] t143431 = true := by
  decide +kernel
def t143430 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t143430_ok : checkTreeNode 12 85 12 [1,4,8,11,9,6,0,7,3,0,2] [] [] t143430 = true := by
  decide +kernel
def t143429 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143429_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,0,7,3,0,2] [11] [] t143429 = true := by
  decide +kernel
def t143428 : CertTree := (.advance 8 10 t176664)
theorem t143428_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,7,0,3,9,2] [] [] t143428 = true := by
  dsimp only [t143428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176664_ok]
  decide +kernel
def t143427 : CertTree := (.branch false t176660 [(2,t176661),(4,t176662),(7,t176663)])
theorem t143427_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,9,0,3,8,2] [] [] t143427 = true := by
  dsimp only [t143427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176660_ok,t176661_ok,t176662_ok,t176663_ok]
  decide +kernel
def t143426 : CertTree := (.branch false t176656 [(2,t176657),(6,t176658),(7,t176659)])
theorem t143426_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,0,3,8,2] [] [] t143426 = true := by
  dsimp only [t143426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176656_ok,t176657_ok,t176658_ok,t176659_ok]
  decide +kernel
def t143425 : CertTree := (.advance 0 3 t176655)
theorem t143425_ok : checkTreeNode 12 85 12 [1,4,7,0,9,6,8,10,3,0,2] [] [] t143425 = true := by
  dsimp only [t143425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176655_ok]
  decide +kernel
def t143424 : CertTree := (.advance 0 3 t176654)
theorem t143424_ok : checkTreeNode 12 85 12 [1,4,7,0,8,6,9,10,3,0,2] [] [] t143424 = true := by
  dsimp only [t143424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176654_ok]
  decide +kernel
def t104242 : CertTree := (.branch false t143441 [(2,t143442),(4,t143443),(6,t143444),(7,t143445)])
theorem t104242_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,0,0,3,7,2] [] [] t104242 = true := by
  dsimp only [t104242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143441_ok,t143442_ok,t143443_ok,t143444_ok,t143445_ok]
  decide +kernel
def t104241 : CertTree := (.branch false t143437 [(2,t143438),(6,t143439),(9,t143440)])
theorem t104241_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,0,7,3,0,2] [] [] t104241 = true := by
  dsimp only [t104241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143437_ok,t143438_ok,t143439_ok,t143440_ok]
  decide +kernel
def t104240 : CertTree := (.branch false t143433 [(2,t143434),(6,t143435),(9,t143436)])
theorem t104240_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,0,7,3,0,2] [] [] t104240 = true := by
  dsimp only [t104240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143433_ok,t143434_ok,t143435_ok,t143436_ok]
  decide +kernel
def t104239 : CertTree := (.branch false t143429 [(3,t143430),(6,t143431),(9,t143432)])
theorem t104239_ok : checkTreeNode 12 85 11 [1,4,8,0,9,6,0,7,3,0,2] [] [] t104239 = true := by
  dsimp only [t104239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143429_ok,t143430_ok,t143431_ok,t143432_ok]
  decide +kernel
def t104238 : CertTree := (.conflictDup 5 7 8 10)
theorem t104238_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,7,0,3,10,2] [] [] t104238 = true := by
  decide +kernel
def t104237 : CertTree := (.conflictDup 5 7 7 9)
theorem t104237_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,7,10,3,0,2] [] [] t104237 = true := by
  decide +kernel
def t104236 : CertTree := (.conflictDup 1 3 4 6)
theorem t104236_ok : checkTreeNode 12 85 11 [1,4,10,9,8,6,7,0,3,0,2] [] [] t104236 = true := by
  decide +kernel
def t104235 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104235_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,7,0,3,0,2] [10] [] t104235 = true := by
  decide +kernel
def t104234 : CertTree := (.conflictDup 5 7 7 9)
theorem t104234_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,7,10,3,9,2] [] [] t104234 = true := by
  decide +kernel
def t104233 : CertTree := (.advance 9 11 t143428)
theorem t104233_ok : checkTreeNode 12 85 11 [1,4,0,8,10,6,7,0,3,9,2] [] [] t104233 = true := by
  dsimp only [t104233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143428_ok]
  decide +kernel
def t104232 : CertTree := (.conflictDup 1 3 8 11)
theorem t104232_ok : checkTreeNode 12 85 11 [1,4,10,8,0,6,7,0,3,9,2] [] [] t104232 = true := by
  decide +kernel
def t104231 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104231_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,7,0,3,9,2] [10] [] t104231 = true := by
  decide +kernel
def t104230 : CertTree := (.conflictDup 4 6 8 11)
theorem t104230_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,7,0,3,10,2] [] [] t104230 = true := by
  decide +kernel
def t104229 : CertTree := (.conflictDup 5 7 7 9)
theorem t104229_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,7,10,3,0,2] [] [] t104229 = true := by
  decide +kernel
def t104228 : CertTree := (.conflictDup 1 4 4 7)
theorem t104228_ok : checkTreeNode 12 85 11 [1,4,10,8,9,6,7,0,3,0,2] [] [] t104228 = true := by
  decide +kernel
def t104227 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104227_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,7,0,3,0,2] [10] [] t104227 = true := by
  decide +kernel
def t104226 : CertTree := (.conflictDup 4 6 8 10)
theorem t104226_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,8,3,10,2] [] [] t104226 = true := by
  decide +kernel
def t104225 : CertTree := (.conflictDup 3 5 5 7)
theorem t104225_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,10,8,3,0,2] [] [] t104225 = true := by
  decide +kernel
def t104224 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t104224_ok : checkTreeNode 12 85 11 [1,4,10,9,7,6,0,8,3,0,2] [] [] t104224 = true := by
  decide +kernel
def t104223 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104223_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,8,3,0,2] [10] [] t104223 = true := by
  decide +kernel
def t104222 : CertTree := (.conflictDup 4 6 8 10)
theorem t104222_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,8,0,3,10,2] [] [] t104222 = true := by
  decide +kernel
def t104221 : CertTree := (.conflictDup 4 6 7 9)
theorem t104221_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,8,10,3,0,2] [] [] t104221 = true := by
  decide +kernel
def t104220 : CertTree := (.conflictDup 1 3 5 7)
theorem t104220_ok : checkTreeNode 12 85 11 [1,4,10,9,7,6,8,0,3,0,2] [] [] t104220 = true := by
  decide +kernel
def t104219 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104219_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,8,0,3,0,2] [10] [] t104219 = true := by
  decide +kernel
def t104218 : CertTree := (.conflictDup 4 6 7 9)
theorem t104218_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,10,3,9,2] [] [] t104218 = true := by
  decide +kernel
def t104217 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t104217_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,10,0,3,9,2] [] [] t104217 = true := by
  decide +kernel
def t104216 : CertTree := (.conflictDup 1 3 8 11)
theorem t104216_ok : checkTreeNode 12 85 11 [1,4,10,8,7,6,0,0,3,9,2] [] [] t104216 = true := by
  decide +kernel
def t104215 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t104215_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,0,3,9,2] [10] [] t104215 = true := by
  decide +kernel
def t104214 : CertTree := (.conflictDup 7 9 9 11)
theorem t104214_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,9,3,10,2] [] [] t104214 = true := by
  decide +kernel
def t104213 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104213_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,10,9,3,0,2] [] [] t104213 = true := by
  decide +kernel
def t104212 : CertTree := (.conflictDup 0 3 3 5)
theorem t104212_ok : checkTreeNode 12 85 11 [1,4,10,8,7,6,0,9,3,0,2] [] [] t104212 = true := by
  decide +kernel
def t104211 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104211_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,9,3,0,2] [10] [] t104211 = true := by
  decide +kernel
def t104210 : CertTree := (.advance 8 10 t143427)
theorem t104210_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,9,0,3,8,2] [] [] t104210 = true := by
  dsimp only [t104210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143427_ok]
  decide +kernel
def t104209 : CertTree := (.advance 8 10 t143426)
theorem t104209_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,0,3,8,2] [] [] t104209 = true := by
  dsimp only [t104209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143426_ok]
  decide +kernel
def t104208 : CertTree := (.conflictDup 4 6 8 11)
theorem t104208_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,8,3,10,2] [] [] t104208 = true := by
  decide +kernel
def t104207 : CertTree := (.conflictDup 3 5 5 7)
theorem t104207_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,10,8,3,0,2] [] [] t104207 = true := by
  decide +kernel
def t104206 : CertTree := (.conflictDup 0 3 4 6)
theorem t104206_ok : checkTreeNode 12 85 11 [1,4,10,7,9,6,0,8,3,0,2] [] [] t104206 = true := by
  decide +kernel
def t104205 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104205_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,8,3,0,2] [10] [] t104205 = true := by
  decide +kernel
def t104204 : CertTree := (.conflictDup 4 6 8 11)
theorem t104204_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,8,0,3,10,2] [] [] t104204 = true := by
  decide +kernel
def t104203 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104203_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,8,10,3,0,2] [] [] t104203 = true := by
  decide +kernel
def t104202 : CertTree := (.conflictDup 1 3 5 7)
theorem t104202_ok : checkTreeNode 12 85 11 [1,4,10,7,9,6,8,0,3,0,2] [] [] t104202 = true := by
  decide +kernel
def t104201 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104201_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,8,0,3,0,2] [10] [] t104201 = true := by
  decide +kernel
def t104200 : CertTree := (.conflictDup 7 9 9 11)
theorem t104200_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,9,3,10,2] [] [] t104200 = true := by
  decide +kernel
def t104199 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104199_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,10,9,3,0,2] [] [] t104199 = true := by
  decide +kernel
def t104198 : CertTree := (.conflictDup 1 3 4 6)
theorem t104198_ok : checkTreeNode 12 85 11 [1,4,10,7,8,6,0,9,3,0,2] [] [] t104198 = true := by
  decide +kernel
def t104197 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104197_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,9,3,0,2] [10] [] t104197 = true := by
  decide +kernel
def t104196 : CertTree := (.conflictDup 0 3 9 11)
theorem t104196_ok : checkTreeNode 12 85 11 [1,4,7,0,9,6,8,0,3,10,2] [] [] t104196 = true := by
  decide +kernel
def t104195 : CertTree := (.advance 1 3 t143425)
theorem t104195_ok : checkTreeNode 12 85 11 [1,4,7,0,9,6,8,10,3,0,2] [] [] t104195 = true := by
  dsimp only [t104195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143425_ok]
  decide +kernel
def t104194 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t104194_ok : checkTreeNode 12 85 11 [1,4,7,10,9,6,8,0,3,0,2] [] [] t104194 = true := by
  decide +kernel
def t104193 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104193_ok : checkTreeNode 12 85 11 [1,4,7,0,9,6,8,0,3,0,2] [10] [] t104193 = true := by
  decide +kernel
def t104192 : CertTree := (.conflictDup 0 3 9 11)
theorem t104192_ok : checkTreeNode 12 85 11 [1,4,7,0,8,6,9,0,3,10,2] [] [] t104192 = true := by
  decide +kernel
def t104191 : CertTree := (.advance 1 3 t143424)
theorem t104191_ok : checkTreeNode 12 85 11 [1,4,7,0,8,6,9,10,3,0,2] [] [] t104191 = true := by
  dsimp only [t104191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143424_ok]
  decide +kernel
def t104190 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t104190_ok : checkTreeNode 12 85 11 [1,4,7,10,8,6,9,0,3,0,2] [] [] t104190 = true := by
  decide +kernel
def t104189 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104189_ok : checkTreeNode 12 85 11 [1,4,7,0,8,6,9,0,3,0,2] [10] [] t104189 = true := by
  decide +kernel
def t66371 : CertTree := (.advance 8 10 t104242)
theorem t66371_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,0,3,7,2] [] [] t66371 = true := by
  dsimp only [t66371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104242_ok]
  decide +kernel
def t66370 : CertTree := (.conflictDup 4 6 8 11)
theorem t66370_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,7,3,9,2] [] [] t66370 = true := by
  decide +kernel
def t66369 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66369_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,9,7,3,0,2] [] [] t66369 = true := by
  decide +kernel
def t66368 : CertTree := (.advance 7 9 t104241)
theorem t66368_ok : checkTreeNode 12 85 10 [1,4,0,9,8,6,0,7,3,0,2] [] [] t66368 = true := by
  dsimp only [t66368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104241_ok]
  decide +kernel
def t66367 : CertTree := (.conflictDup 0 3 4 6)
theorem t66367_ok : checkTreeNode 12 85 10 [1,4,9,0,8,6,0,7,3,0,2] [] [] t66367 = true := by
  decide +kernel
def t66366 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t66366_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,7,3,0,2] [9] [] t66366 = true := by
  decide +kernel
def t66365 : CertTree := (.dual 5 [(1,p 0x131ce61a314824418818c2),(1,p 0x739c294a)] [])
theorem t66365_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,7,3,9,2] [] [] t66365 = true := by
  decide +kernel
def t66364 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66364_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,9,7,3,0,2] [] [] t66364 = true := by
  decide +kernel
def t66363 : CertTree := (.advance 7 9 t104240)
theorem t66363_ok : checkTreeNode 12 85 10 [1,4,0,8,9,6,0,7,3,0,2] [] [] t66363 = true := by
  dsimp only [t66363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104240_ok]
  decide +kernel
def t66362 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66362_ok : checkTreeNode 12 85 10 [1,4,9,8,0,6,0,7,3,0,2] [] [] t66362 = true := by
  decide +kernel
def t66361 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66361_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,7,3,0,2] [9] [] t66361 = true := by
  decide +kernel
def t66360 : CertTree := (.conflictDup 1 3 8 10)
theorem t66360_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,7,3,9,2] [] [] t66360 = true := by
  decide +kernel
def t66359 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e68841842082102)] [])
theorem t66359_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,9,7,3,0,2] [] [] t66359 = true := by
  decide +kernel
def t66358 : CertTree := (.advance 7 9 t104239)
theorem t66358_ok : checkTreeNode 12 85 10 [1,4,8,0,9,6,0,7,3,0,2] [] [] t66358 = true := by
  dsimp only [t66358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104239_ok]
  decide +kernel
def t66357 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66357_ok : checkTreeNode 12 85 10 [1,4,8,9,0,6,0,7,3,0,2] [] [] t66357 = true := by
  decide +kernel
def t66356 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t66356_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,7,3,0,2] [9] [] t66356 = true := by
  decide +kernel
def t66355 : CertTree := (.conflictDup 4 6 8 11)
theorem t66355_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,0,3,9,2] [] [] t66355 = true := by
  decide +kernel
def t66354 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66354_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,9,3,0,2] [] [] t66354 = true := by
  decide +kernel
def t66353 : CertTree := (.branch false t104235 [(2,t104236),(7,t104237),(9,t104238)])
theorem t66353_ok : checkTreeNode 12 85 10 [1,4,0,9,8,6,7,0,3,0,2] [] [] t66353 = true := by
  dsimp only [t66353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104235_ok,t104236_ok,t104237_ok,t104238_ok]
  decide +kernel
def t66352 : CertTree := (.conflictDup 1 3 5 7)
theorem t66352_ok : checkTreeNode 12 85 10 [1,4,9,0,8,6,7,0,3,0,2] [] [] t66352 = true := by
  decide +kernel
def t66351 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66351_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,0,3,0,2] [9] [] t66351 = true := by
  decide +kernel
def t66350 : CertTree := (.branch false t104231 [(2,t104232),(4,t104233),(7,t104234)])
theorem t66350_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,0,3,9,2] [] [] t66350 = true := by
  dsimp only [t66350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104231_ok,t104232_ok,t104233_ok,t104234_ok]
  decide +kernel
def t66349 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66349_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,9,3,0,2] [] [] t66349 = true := by
  decide +kernel
def t66348 : CertTree := (.branch false t104227 [(2,t104228),(7,t104229),(9,t104230)])
theorem t66348_ok : checkTreeNode 12 85 10 [1,4,0,8,9,6,7,0,3,0,2] [] [] t66348 = true := by
  dsimp only [t66348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104227_ok,t104228_ok,t104229_ok,t104230_ok]
  decide +kernel
def t66347 : CertTree := (.conflictDup 1 3 5 7)
theorem t66347_ok : checkTreeNode 12 85 10 [1,4,9,8,0,6,7,0,3,0,2] [] [] t66347 = true := by
  decide +kernel
def t66346 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66346_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,0,3,0,2] [9] [] t66346 = true := by
  decide +kernel
def t66345 : CertTree := (.conflictDup 7 9 9 11)
theorem t66345_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,8,3,9,2] [] [] t66345 = true := by
  decide +kernel
def t66344 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66344_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,9,8,3,0,2] [] [] t66344 = true := by
  decide +kernel
def t66343 : CertTree := (.branch false t104223 [(2,t104224),(6,t104225),(9,t104226)])
theorem t66343_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,0,8,3,0,2] [] [] t66343 = true := by
  dsimp only [t66343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104223_ok,t104224_ok,t104225_ok,t104226_ok]
  decide +kernel
def t66342 : CertTree := (.conflictDup 1 3 4 6)
theorem t66342_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,0,8,3,0,2] [] [] t66342 = true := by
  decide +kernel
def t66341 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t66341_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,8,3,0,2] [9] [] t66341 = true := by
  decide +kernel
def t66340 : CertTree := (.conflictDup 5 7 8 11)
theorem t66340_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,0,3,9,2] [] [] t66340 = true := by
  decide +kernel
def t66339 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66339_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,9,3,0,2] [] [] t66339 = true := by
  decide +kernel
def t66338 : CertTree := (.branch false t104219 [(2,t104220),(7,t104221),(9,t104222)])
theorem t66338_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,8,0,3,0,2] [] [] t66338 = true := by
  dsimp only [t66338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104219_ok,t104220_ok,t104221_ok,t104222_ok]
  decide +kernel
def t66337 : CertTree := (.conflictDup 0 3 5 7)
theorem t66337_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,8,0,3,0,2] [] [] t66337 = true := by
  decide +kernel
def t66336 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66336_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,0,3,0,2] [9] [] t66336 = true := by
  decide +kernel
def t66335 : CertTree := (.branch false t104215 [(2,t104216),(6,t104217),(7,t104218)])
theorem t66335_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,0,3,9,2] [] [] t66335 = true := by
  dsimp only [t66335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104215_ok,t104216_ok,t104217_ok,t104218_ok]
  decide +kernel
def t66334 : CertTree := (.branch false t104211 [(2,t104212),(6,t104213),(9,t104214)])
theorem t66334_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,9,3,0,2] [] [] t66334 = true := by
  dsimp only [t66334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104211_ok,t104212_ok,t104213_ok,t104214_ok]
  decide +kernel
def t66333 : CertTree := (.conflictDup 3 5 5 7)
theorem t66333_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,9,0,3,0,2] [] [] t66333 = true := by
  decide +kernel
def t66332 : CertTree := (.conflictDup 1 3 4 6)
theorem t66332_ok : checkTreeNode 12 85 10 [1,4,9,8,7,6,0,0,3,0,2] [] [] t66332 = true := by
  decide +kernel
def t66331 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66331_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,0,3,0,2] [9] [] t66331 = true := by
  decide +kernel
def t66330 : CertTree := (.dual 10002 [(1429,p 0x111ce61a314824418820c2),(1428,p 0xe738529418c6),(2857,p 0x739c294a),(1429,p 0x39ce)] [])
theorem t66330_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,9,3,8,2] [] [] t66330 = true := by
  decide +kernel
def t66329 : CertTree := (.advance 9 11 t104210)
theorem t66329_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,0,3,8,2] [] [] t66329 = true := by
  dsimp only [t66329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104210_ok]
  decide +kernel
def t66328 : CertTree := (.advance 9 11 t104209)
theorem t66328_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,0,3,8,2] [] [] t66328 = true := by
  dsimp only [t66328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104209_ok]
  decide +kernel
def t66327 : CertTree := (.conflictDup 1 3 8 11)
theorem t66327_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,0,3,8,2] [] [] t66327 = true := by
  decide +kernel
def t66326 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t66326_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,0,3,8,2] [9] [] t66326 = true := by
  decide +kernel
def t66325 : CertTree := (.conflictDup 7 9 9 11)
theorem t66325_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,8,3,9,2] [] [] t66325 = true := by
  decide +kernel
def t66324 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66324_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,8,3,0,2] [] [] t66324 = true := by
  decide +kernel
def t66323 : CertTree := (.branch false t104205 [(2,t104206),(6,t104207),(9,t104208)])
theorem t66323_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,8,3,0,2] [] [] t66323 = true := by
  dsimp only [t66323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104205_ok,t104206_ok,t104207_ok,t104208_ok]
  decide +kernel
def t66322 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66322_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,8,3,0,2] [] [] t66322 = true := by
  decide +kernel
def t66321 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66321_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,8,3,0,2] [9] [] t66321 = true := by
  decide +kernel
def t66320 : CertTree := (.conflictDup 5 7 8 11)
theorem t66320_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,0,3,9,2] [] [] t66320 = true := by
  decide +kernel
def t66319 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66319_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,9,3,0,2] [] [] t66319 = true := by
  decide +kernel
def t66318 : CertTree := (.branch false t104201 [(2,t104202),(7,t104203),(9,t104204)])
theorem t66318_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,8,0,3,0,2] [] [] t66318 = true := by
  dsimp only [t66318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104201_ok,t104202_ok,t104203_ok,t104204_ok]
  decide +kernel
def t66317 : CertTree := (.conflictDup 0 3 5 7)
theorem t66317_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,8,0,3,0,2] [] [] t66317 = true := by
  decide +kernel
def t66316 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66316_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,0,3,0,2] [9] [] t66316 = true := by
  decide +kernel
def t66315 : CertTree := (.conflictDup 4 6 8 11)
theorem t66315_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,0,3,9,2] [] [] t66315 = true := by
  decide +kernel
def t66314 : CertTree := (.branch false t104197 [(2,t104198),(6,t104199),(9,t104200)])
theorem t66314_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,9,3,0,2] [] [] t66314 = true := by
  dsimp only [t66314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104197_ok,t104198_ok,t104199_ok,t104200_ok]
  decide +kernel
def t66313 : CertTree := (.conflictDup 3 5 5 7)
theorem t66313_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,9,0,3,0,2] [] [] t66313 = true := by
  decide +kernel
def t66312 : CertTree := (.conflictDup 0 3 4 6)
theorem t66312_ok : checkTreeNode 12 85 10 [1,4,9,7,8,6,0,0,3,0,2] [] [] t66312 = true := by
  decide +kernel
def t66311 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66311_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,0,3,0,2] [9] [] t66311 = true := by
  decide +kernel
def t66310 : CertTree := (.conflictDup 1 3 9 11)
theorem t66310_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,8,0,3,9,2] [] [] t66310 = true := by
  decide +kernel
def t66309 : CertTree := (.conflictDup 0 3 7 9)
theorem t66309_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,8,9,3,0,2] [] [] t66309 = true := by
  decide +kernel
def t66308 : CertTree := (.branch false t104193 [(3,t104194),(7,t104195),(9,t104196)])
theorem t66308_ok : checkTreeNode 12 85 10 [1,4,7,0,9,6,8,0,3,0,2] [] [] t66308 = true := by
  dsimp only [t66308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104193_ok,t104194_ok,t104195_ok,t104196_ok]
  decide +kernel
def t66307 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t66307_ok : checkTreeNode 12 85 10 [1,4,7,9,0,6,8,0,3,0,2] [] [] t66307 = true := by
  decide +kernel
def t66306 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66306_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,8,0,3,0,2] [9] [] t66306 = true := by
  decide +kernel
def t66305 : CertTree := (.conflictDup 1 3 9 11)
theorem t66305_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,0,3,9,2] [] [] t66305 = true := by
  decide +kernel
def t66304 : CertTree := (.conflictDup 0 3 7 9)
theorem t66304_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,9,3,0,2] [] [] t66304 = true := by
  decide +kernel
def t66303 : CertTree := (.branch false t104189 [(3,t104190),(7,t104191),(9,t104192)])
theorem t66303_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,9,0,3,0,2] [] [] t66303 = true := by
  dsimp only [t66303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104189_ok,t104190_ok,t104191_ok,t104192_ok]
  decide +kernel
def t66302 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t66302_ok : checkTreeNode 12 85 10 [1,4,7,9,8,6,0,0,3,0,2] [] [] t66302 = true := by
  decide +kernel
def t66301 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66301_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,0,3,0,2] [9] [] t66301 = true := by
  decide +kernel
def t35615 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t35615_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,8,3,7,2] [] [] t35615 = true := by
  decide +kernel
def t35614 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t35614_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,0,3,7,2] [] [] t35614 = true := by
  decide +kernel
def t35613 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t35613_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,0,3,7,2] [] [] t35613 = true := by
  decide +kernel
def t35612 : CertTree := (.advance 9 11 t66371)
theorem t35612_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,0,3,7,2] [] [] t35612 = true := by
  dsimp only [t35612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66371_ok]
  decide +kernel
def t35611 : CertTree := (.conflictDup 1 3 8 11)
theorem t35611_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,0,3,7,2] [] [] t35611 = true := by
  decide +kernel
def t35610 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t35610_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,0,3,7,2] [8] [] t35610 = true := by
  decide +kernel
def t35609 : CertTree := (.conflictDup 7 9 9 11)
theorem t35609_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,7,3,8,2] [] [] t35609 = true := by
  decide +kernel
def t35608 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t35608_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,7,3,0,2] [] [] t35608 = true := by
  decide +kernel
def t35607 : CertTree := (.branch false t66366 [(2,t66367),(3,t66368),(6,t66369),(9,t66370)])
theorem t35607_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,7,3,0,2] [] [] t35607 = true := by
  dsimp only [t35607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66366_ok,t66367_ok,t66368_ok,t66369_ok,t66370_ok]
  decide +kernel
def t35606 : CertTree := (.branch false t66361 [(2,t66362),(4,t66363),(6,t66364),(9,t66365)])
theorem t35606_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,7,3,0,2] [] [] t35606 = true := by
  dsimp only [t35606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66361_ok,t66362_ok,t66363_ok,t66364_ok,t66365_ok]
  decide +kernel
def t35605 : CertTree := (.branch false t66356 [(3,t66357),(4,t66358),(6,t66359),(9,t66360)])
theorem t35605_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,7,3,0,2] [] [] t35605 = true := by
  dsimp only [t35605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66356_ok,t66357_ok,t66358_ok,t66359_ok,t66360_ok]
  decide +kernel
def t35604 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t35604_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,7,3,0,2] [8] [] t35604 = true := by
  decide +kernel
def t35603 : CertTree := (.conflictDup 5 7 8 11)
theorem t35603_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,0,3,8,2] [] [] t35603 = true := by
  decide +kernel
def t35602 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t35602_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,8,3,0,2] [] [] t35602 = true := by
  decide +kernel
def t35601 : CertTree := (.branch false t66351 [(2,t66352),(3,t66353),(7,t66354),(9,t66355)])
theorem t35601_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,7,0,3,0,2] [] [] t35601 = true := by
  dsimp only [t35601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66351_ok,t66352_ok,t66353_ok,t66354_ok,t66355_ok]
  decide +kernel
def t35600 : CertTree := (.branch false t66346 [(2,t66347),(4,t66348),(7,t66349),(9,t66350)])
theorem t35600_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,7,0,3,0,2] [] [] t35600 = true := by
  dsimp only [t35600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66346_ok,t66347_ok,t66348_ok,t66349_ok,t66350_ok]
  decide +kernel
def t35599 : CertTree := (.conflictDup 0 3 5 7)
theorem t35599_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,7,0,3,0,2] [] [] t35599 = true := by
  decide +kernel
def t35598 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t35598_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,0,3,0,2] [8] [] t35598 = true := by
  decide +kernel
def t35597 : CertTree := (.conflictDup 4 6 8 11)
theorem t35597_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,0,3,8,2] [] [] t35597 = true := by
  decide +kernel
def t35596 : CertTree := (.branch false t66341 [(2,t66342),(3,t66343),(6,t66344),(9,t66345)])
theorem t35596_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,8,3,0,2] [] [] t35596 = true := by
  dsimp only [t35596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66341_ok,t66342_ok,t66343_ok,t66344_ok,t66345_ok]
  decide +kernel
def t35595 : CertTree := (.branch false t66336 [(2,t66337),(3,t66338),(7,t66339),(9,t66340)])
theorem t35595_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,8,0,3,0,2] [] [] t35595 = true := by
  dsimp only [t35595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66336_ok,t66337_ok,t66338_ok,t66339_ok,t66340_ok]
  decide +kernel
def t35594 : CertTree := (.branch false t66331 [(2,t66332),(6,t66333),(7,t66334),(9,t66335)])
theorem t35594_ok : checkTreeNode 12 85 9 [1,4,0,8,7,6,0,0,3,0,2] [] [] t35594 = true := by
  dsimp only [t35594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66331_ok,t66332_ok,t66333_ok,t66334_ok,t66335_ok]
  decide +kernel
def t35593 : CertTree := (.conflictDup 0 3 4 6)
theorem t35593_ok : checkTreeNode 12 85 9 [1,4,8,0,7,6,0,0,3,0,2] [] [] t35593 = true := by
  decide +kernel
def t35592 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t35592_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,0,3,0,2] [8] [] t35592 = true := by
  decide +kernel
def t35591 : CertTree := (.branch false t66326 [(2,t66327),(4,t66328),(6,t66329),(7,t66330)])
theorem t35591_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,0,3,8,2] [] [] t35591 = true := by
  dsimp only [t35591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66326_ok,t66327_ok,t66328_ok,t66329_ok,t66330_ok]
  decide +kernel
def t35590 : CertTree := (.branch false t66321 [(2,t66322),(4,t66323),(6,t66324),(9,t66325)])
theorem t35590_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,8,3,0,2] [] [] t35590 = true := by
  dsimp only [t35590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66321_ok,t66322_ok,t66323_ok,t66324_ok,t66325_ok]
  decide +kernel
def t35589 : CertTree := (.branch false t66316 [(2,t66317),(4,t66318),(7,t66319),(9,t66320)])
theorem t35589_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,8,0,3,0,2] [] [] t35589 = true := by
  dsimp only [t35589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66316_ok,t66317_ok,t66318_ok,t66319_ok,t66320_ok]
  decide +kernel
def t35588 : CertTree := (.branch false t66311 [(2,t66312),(6,t66313),(7,t66314),(9,t66315)])
theorem t35588_ok : checkTreeNode 12 85 9 [1,4,0,7,8,6,0,0,3,0,2] [] [] t35588 = true := by
  dsimp only [t35588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66311_ok,t66312_ok,t66313_ok,t66314_ok,t66315_ok]
  decide +kernel
def t35587 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35587_ok : checkTreeNode 12 85 9 [1,4,8,7,0,6,0,0,3,0,2] [] [] t35587 = true := by
  decide +kernel
def t35586 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t35586_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,0,3,0,2] [8] [] t35586 = true := by
  decide +kernel
def t35585 : CertTree := (.conflictDup 1 3 8 10)
theorem t35585_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,0,3,8,2] [] [] t35585 = true := by
  decide +kernel
def t35584 : CertTree := (.conflictDup 1 3 7 9)
theorem t35584_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,8,3,0,2] [] [] t35584 = true := by
  decide +kernel
def t35583 : CertTree := (.branch false t66306 [(3,t66307),(4,t66308),(7,t66309),(9,t66310)])
theorem t35583_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,8,0,3,0,2] [] [] t35583 = true := by
  dsimp only [t35583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66306_ok,t66307_ok,t66308_ok,t66309_ok,t66310_ok]
  decide +kernel
def t35582 : CertTree := (.branch false t66301 [(3,t66302),(6,t66303),(7,t66304),(9,t66305)])
theorem t35582_ok : checkTreeNode 12 85 9 [1,4,7,0,8,6,0,0,3,0,2] [] [] t35582 = true := by
  dsimp only [t35582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66301_ok,t66302_ok,t66303_ok,t66304_ok,t66305_ok]
  decide +kernel
def t35581 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35581_ok : checkTreeNode 12 85 9 [1,4,7,8,0,6,0,0,3,0,2] [] [] t35581 = true := by
  decide +kernel
def t35580 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t35580_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,0,3,0,2] [8] [] t35580 = true := by
  decide +kernel
def t17988 : CertTree := (.branch false t35610 [(2,t35611),(3,t35612),(4,t35613),(6,t35614),(7,t35615)])
theorem t17988_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,0,3,7,2] [] [] t17988 = true := by
  dsimp only [t17988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35610_ok,t35611_ok,t35612_ok,t35613_ok,t35614_ok,t35615_ok]
  decide +kernel
def t17987 : CertTree := (.branch false t35604 [(2,t35605),(3,t35606),(4,t35607),(6,t35608),(9,t35609)])
theorem t17987_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,7,3,0,2] [] [] t17987 = true := by
  dsimp only [t17987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35604_ok,t35605_ok,t35606_ok,t35607_ok,t35608_ok,t35609_ok]
  decide +kernel
def t17986 : CertTree := (.branch false t35598 [(2,t35599),(3,t35600),(4,t35601),(7,t35602),(9,t35603)])
theorem t17986_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,7,0,3,0,2] [] [] t17986 = true := by
  dsimp only [t17986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35598_ok,t35599_ok,t35600_ok,t35601_ok,t35602_ok,t35603_ok]
  decide +kernel
def t17985 : CertTree := (.branch false t35592 [(2,t35593),(3,t35594),(6,t35595),(7,t35596),(9,t35597)])
theorem t17985_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,0,0,3,0,2] [] [] t17985 = true := by
  dsimp only [t17985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35592_ok,t35593_ok,t35594_ok,t35595_ok,t35596_ok,t35597_ok]
  decide +kernel
def t17984 : CertTree := (.branch false t35586 [(2,t35587),(4,t35588),(6,t35589),(7,t35590),(9,t35591)])
theorem t17984_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,0,0,3,0,2] [] [] t17984 = true := by
  dsimp only [t17984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35586_ok,t35587_ok,t35588_ok,t35589_ok,t35590_ok,t35591_ok]
  decide +kernel
def t17983 : CertTree := (.branch false t35580 [(3,t35581),(4,t35582),(6,t35583),(7,t35584),(9,t35585)])
theorem t17983_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,0,0,3,0,2] [] [] t17983 = true := by
  dsimp only [t17983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35580_ok,t35581_ok,t35582_ok,t35583_ok,t35584_ok,t35585_ok]
  decide +kernel
def t17982 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t17982_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,0,3,0,2] [7] [] t17982 = true := by
  decide +kernel
def t8420 : CertTree := (.branch false t17982 [(2,t17983),(3,t17984),(4,t17985),(6,t17986),(7,t17987),(9,t17988)])
theorem t8420_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,0,0,3,0,2] [] [] t8420 = true := by
  dsimp only [t8420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17982_ok,t17983_ok,t17984_ok,t17985_ok,t17986_ok,t17987_ok,t17988_ok]
  decide +kernel
end Pure12L85
