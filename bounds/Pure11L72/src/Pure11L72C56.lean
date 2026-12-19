import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229849 : CertTree := (.conflictDup 1 5 6 10)
theorem t229849_ok : checkTreeNode 11 72 18 [1,6,2,17,4,12,11,3,10,5] [] [] t229849 = true := by
  decide +kernel
def t229848 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229848_ok : checkTreeNode 11 72 18 [1,6,2,0,4,12,11,3,10,5] [17] [] t229848 = true := by
  decide +kernel
def t229847 : CertTree := (.conflictDup 1 5 6 10)
theorem t229847_ok : checkTreeNode 11 72 18 [1,6,2,17,5,10,3,11,12,4] [] [] t229847 = true := by
  decide +kernel
def t229846 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229846_ok : checkTreeNode 11 72 18 [1,6,2,0,5,10,3,11,12,4] [17] [] t229846 = true := by
  decide +kernel
def t228517 : CertTree := (.branch false t229848 [(3,t229849)])
theorem t228517_ok : checkTreeNode 11 72 17 [1,6,2,0,4,12,11,3,10,5] [] [] t228517 = true := by
  dsimp only [t228517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229848_ok,t229849_ok]
  decide +kernel
def t228516 : CertTree := (.conflictDup 4 7 7 10)
theorem t228516_ok : checkTreeNode 11 72 17 [1,11,2,6,15,7,3,16,5,4] [] [] t228516 = true := by
  decide +kernel
def t228515 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228515_ok : checkTreeNode 11 72 17 [1,11,2,6,15,7,3,0,5,4] [16] [] t228515 = true := by
  decide +kernel
def t228514 : CertTree := (.branch false t229846 [(3,t229847)])
theorem t228514_ok : checkTreeNode 11 72 17 [1,6,2,0,5,10,3,11,12,4] [] [] t228514 = true := by
  dsimp only [t228514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229846_ok,t229847_ok]
  decide +kernel
def t225926 : CertTree := (.advance 4 6 t228517)
theorem t225926_ok : checkTreeNode 11 72 16 [1,6,2,0,4,12,11,3,10,5] [] [] t225926 = true := by
  dsimp only [t225926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228517_ok]
  decide +kernel
def t225925 : CertTree := (.conflictDup 0 4 7 9)
theorem t225925_ok : checkTreeNode 11 72 16 [1,11,2,6,0,7,3,15,5,4] [] [] t225925 = true := by
  decide +kernel
def t225924 : CertTree := (.branch false t228515 [(7,t228516)])
theorem t225924_ok : checkTreeNode 11 72 16 [1,11,2,6,15,7,3,0,5,4] [] [] t225924 = true := by
  dsimp only [t225924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228515_ok,t228516_ok]
  decide +kernel
def t225923 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225923_ok : checkTreeNode 11 72 16 [1,11,2,6,0,7,3,0,5,4] [15] [] t225923 = true := by
  decide +kernel
def t225922 : CertTree := (.conflictDup 0 4 7 9)
theorem t225922_ok : checkTreeNode 11 72 16 [1,11,2,7,0,5,3,15,6,4] [] [] t225922 = true := by
  decide +kernel
def t225921 : CertTree := (.conflictDup 1 4 4 6)
theorem t225921_ok : checkTreeNode 11 72 16 [1,11,2,7,15,5,3,0,6,4] [] [] t225921 = true := by
  decide +kernel
def t225920 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t225920_ok : checkTreeNode 11 72 16 [1,11,2,7,0,5,3,0,6,4] [15] [] t225920 = true := by
  decide +kernel
def t225919 : CertTree := (.advance 8 10 t228514)
theorem t225919_ok : checkTreeNode 11 72 16 [1,6,2,0,5,10,3,11,12,4] [] [] t225919 = true := by
  dsimp only [t225919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228514_ok]
  decide +kernel
def t220516 : CertTree := (.advance 8 10 t225926)
theorem t220516_ok : checkTreeNode 11 72 15 [1,6,2,0,4,12,11,3,10,5] [] [] t220516 = true := by
  dsimp only [t220516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225926_ok]
  decide +kernel
def t220515 : CertTree := (.branch false t225923 [(4,t225924),(7,t225925)])
theorem t220515_ok : checkTreeNode 11 72 15 [1,11,2,6,0,7,3,0,5,4] [] [] t220515 = true := by
  dsimp only [t220515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225923_ok,t225924_ok,t225925_ok]
  decide +kernel
def t220514 : CertTree := (.branch false t225920 [(4,t225921),(7,t225922)])
theorem t220514_ok : checkTreeNode 11 72 15 [1,11,2,7,0,5,3,0,6,4] [] [] t220514 = true := by
  dsimp only [t220514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225920_ok,t225921_ok,t225922_ok]
  decide +kernel
def t220513 : CertTree := (.advance 4 6 t225919)
theorem t220513_ok : checkTreeNode 11 72 15 [1,6,2,0,5,10,3,11,12,4] [] [] t220513 = true := by
  dsimp only [t220513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225919_ok]
  decide +kernel
def t208111 : CertTree := (.advance 6 8 t220516)
theorem t208111_ok : checkTreeNode 11 72 14 [1,6,2,0,4,12,11,3,10,5] [] [] t208111 = true := by
  dsimp only [t208111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220516_ok]
  decide +kernel
def t208110 : CertTree := (.advance 0 3 t220515)
theorem t208110_ok : checkTreeNode 11 72 14 [1,11,2,6,0,7,3,0,5,4] [] [] t208110 = true := by
  dsimp only [t208110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220515_ok]
  decide +kernel
def t208109 : CertTree := (.advance 0 3 t220514)
theorem t208109_ok : checkTreeNode 11 72 14 [1,11,2,7,0,5,3,0,6,4] [] [] t208109 = true := by
  dsimp only [t208109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220514_ok]
  decide +kernel
def t208108 : CertTree := (.advance 6 8 t220513)
theorem t208108_ok : checkTreeNode 11 72 14 [1,6,2,0,5,10,3,11,12,4] [] [] t208108 = true := by
  dsimp only [t208108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220513_ok]
  decide +kernel
def t184714 : CertTree := (.advance 7 9 t208111)
theorem t184714_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,11,3,10,5] [] [] t184714 = true := by
  dsimp only [t184714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208111_ok]
  decide +kernel
def t184713 : CertTree := (.conflictDup 2 5 7 10)
theorem t184713_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,11,3,10,5] [] [] t184713 = true := by
  decide +kernel
def t184712 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184712_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,11,3,10,5] [12] [] t184712 = true := by
  decide +kernel
def t184711 : CertTree := (.conflictDup 4 6 8 10)
theorem t184711_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,10,3,11,5] [] [] t184711 = true := by
  decide +kernel
def t184710 : CertTree := (.conflictDup 3 5 8 10)
theorem t184710_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,10,3,11,5] [] [] t184710 = true := by
  decide +kernel
def t184709 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184709_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,10,3,11,5] [12] [] t184709 = true := by
  decide +kernel
def t184708 : CertTree := (.conflictDup 4 6 7 9)
theorem t184708_ok : checkTreeNode 11 72 13 [1,6,2,0,4,11,10,3,12,5] [] [] t184708 = true := by
  decide +kernel
def t184707 : CertTree := (.conflictDup 1 5 5 8)
theorem t184707_ok : checkTreeNode 11 72 13 [1,6,2,12,4,11,10,3,0,5] [] [] t184707 = true := by
  decide +kernel
def t184706 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184706_ok : checkTreeNode 11 72 13 [1,6,2,0,4,11,10,3,0,5] [12] [] t184706 = true := by
  decide +kernel
def t184705 : CertTree := (.advance 1 3 t208110)
theorem t184705_ok : checkTreeNode 11 72 13 [1,11,2,6,0,7,3,0,5,4] [] [] t184705 = true := by
  dsimp only [t184705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208110_ok]
  decide +kernel
def t184704 : CertTree := (.advance 1 3 t208109)
theorem t184704_ok : checkTreeNode 11 72 13 [1,11,2,7,0,5,3,0,6,4] [] [] t184704 = true := by
  dsimp only [t184704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208109_ok]
  decide +kernel
def t184703 : CertTree := (.conflictDup 5 7 8 10)
theorem t184703_ok : checkTreeNode 11 72 13 [1,6,2,0,5,12,3,10,11,4] [] [] t184703 = true := by
  decide +kernel
def t184702 : CertTree := (.conflictDup 1 5 7 10)
theorem t184702_ok : checkTreeNode 11 72 13 [1,6,2,12,5,0,3,10,11,4] [] [] t184702 = true := by
  decide +kernel
def t184701 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184701_ok : checkTreeNode 11 72 13 [1,6,2,0,5,0,3,10,11,4] [12] [] t184701 = true := by
  decide +kernel
def t184700 : CertTree := (.conflictDup 4 6 8 10)
theorem t184700_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,3,10,12,4] [] [] t184700 = true := by
  decide +kernel
def t184699 : CertTree := (.conflictDup 2 4 5 7)
theorem t184699_ok : checkTreeNode 11 72 13 [1,6,2,12,5,11,3,10,0,4] [] [] t184699 = true := by
  decide +kernel
def t184698 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184698_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,3,10,0,4] [12] [] t184698 = true := by
  decide +kernel
def t184697 : CertTree := (.advance 5 7 t208108)
theorem t184697_ok : checkTreeNode 11 72 13 [1,6,2,0,5,10,3,11,12,4] [] [] t184697 = true := by
  dsimp only [t184697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208108_ok]
  decide +kernel
def t184696 : CertTree := (.conflictDup 2 4 6 8)
theorem t184696_ok : checkTreeNode 11 72 13 [1,6,2,12,5,10,3,11,0,4] [] [] t184696 = true := by
  decide +kernel
def t184695 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184695_ok : checkTreeNode 11 72 13 [1,6,2,0,5,10,3,11,0,4] [12] [] t184695 = true := by
  decide +kernel
def t152691 : CertTree := (.branch false t184712 [(3,t184713),(5,t184714)])
theorem t152691_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,11,3,10,5] [] [] t152691 = true := by
  dsimp only [t152691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184712_ok,t184713_ok,t184714_ok]
  decide +kernel
def t152690 : CertTree := (.conflictDup 4 6 8 10)
theorem t152690_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,0,3,10,5] [] [] t152690 = true := by
  decide +kernel
def t152689 : CertTree := (.conflictDup 3 5 8 10)
theorem t152689_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,0,3,10,5] [] [] t152689 = true := by
  decide +kernel
def t152688 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t152688_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,0,3,10,5] [11] [] t152688 = true := by
  decide +kernel
def t152687 : CertTree := (.branch false t184709 [(3,t184710),(5,t184711)])
theorem t152687_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,10,3,11,5] [] [] t152687 = true := by
  dsimp only [t152687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184709_ok,t184710_ok,t184711_ok]
  decide +kernel
def t152686 : CertTree := (.branch false t184706 [(3,t184707),(8,t184708)])
theorem t152686_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,10,3,0,5] [] [] t152686 = true := by
  dsimp only [t152686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184706_ok,t184707_ok,t184708_ok]
  decide +kernel
def t152685 : CertTree := (.conflictDup 2 4 6 8)
theorem t152685_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,10,3,0,5] [] [] t152685 = true := by
  decide +kernel
def t152684 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152684_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,10,3,0,5] [11] [] t152684 = true := by
  decide +kernel
def t152683 : CertTree := (.conflictDup 4 6 7 9)
theorem t152683_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,0,3,11,5] [] [] t152683 = true := by
  decide +kernel
def t152682 : CertTree := (.conflictDup 4 6 6 8)
theorem t152682_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,11,3,0,5] [] [] t152682 = true := by
  decide +kernel
def t152681 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t152681_ok : checkTreeNode 11 72 12 [1,6,2,11,4,10,0,3,0,5] [] [] t152681 = true := by
  decide +kernel
def t152680 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152680_ok : checkTreeNode 11 72 12 [1,6,2,0,4,10,0,3,0,5] [11] [] t152680 = true := by
  decide +kernel
def t152679 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t152679_ok : checkTreeNode 11 72 12 [1,0,2,6,0,7,3,11,5,4] [] [] t152679 = true := by
  decide +kernel
def t152678 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152678_ok : checkTreeNode 11 72 12 [1,0,2,6,11,7,3,0,5,4] [] [] t152678 = true := by
  decide +kernel
def t152677 : CertTree := (.advance 0 2 t184705)
theorem t152677_ok : checkTreeNode 11 72 12 [1,11,2,6,0,7,3,0,5,4] [] [] t152677 = true := by
  dsimp only [t152677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184705_ok]
  decide +kernel
def t152676 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152676_ok : checkTreeNode 11 72 12 [1,0,2,6,0,7,3,0,5,4] [11] [] t152676 = true := by
  decide +kernel
def t152675 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t152675_ok : checkTreeNode 11 72 12 [1,0,2,7,0,5,3,11,6,4] [] [] t152675 = true := by
  decide +kernel
def t152674 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152674_ok : checkTreeNode 11 72 12 [1,0,2,7,11,5,3,0,6,4] [] [] t152674 = true := by
  decide +kernel
def t152673 : CertTree := (.advance 0 2 t184704)
theorem t152673_ok : checkTreeNode 11 72 12 [1,11,2,7,0,5,3,0,6,4] [] [] t152673 = true := by
  dsimp only [t152673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184704_ok]
  decide +kernel
def t152672 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152672_ok : checkTreeNode 11 72 12 [1,0,2,7,0,5,3,0,6,4] [11] [] t152672 = true := by
  decide +kernel
def t152671 : CertTree := (.conflictDup 6 8 8 10)
theorem t152671_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,3,11,10,4] [] [] t152671 = true := by
  decide +kernel
def t152670 : CertTree := (.conflictDup 5 7 8 10)
theorem t152670_ok : checkTreeNode 11 72 12 [1,6,2,0,5,11,3,0,10,4] [] [] t152670 = true := by
  decide +kernel
def t152669 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t152669_ok : checkTreeNode 11 72 12 [1,6,2,11,5,0,3,0,10,4] [] [] t152669 = true := by
  decide +kernel
def t152668 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t152668_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,3,0,10,4] [11] [] t152668 = true := by
  decide +kernel
def t152667 : CertTree := (.branch false t184701 [(3,t184702),(5,t184703)])
theorem t152667_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,3,10,11,4] [] [] t152667 = true := by
  dsimp only [t152667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184701_ok,t184702_ok,t184703_ok]
  decide +kernel
def t152666 : CertTree := (.branch false t184698 [(3,t184699),(8,t184700)])
theorem t152666_ok : checkTreeNode 11 72 12 [1,6,2,0,5,11,3,10,0,4] [] [] t152666 = true := by
  dsimp only [t152666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184698_ok,t184699_ok,t184700_ok]
  decide +kernel
def t152665 : CertTree := (.conflictDup 2 4 6 8)
theorem t152665_ok : checkTreeNode 11 72 12 [1,6,2,11,5,0,3,10,0,4] [] [] t152665 = true := by
  decide +kernel
def t152664 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152664_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,3,10,0,4] [11] [] t152664 = true := by
  decide +kernel
def t152663 : CertTree := (.conflictDup 4 6 8 10)
theorem t152663_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,3,0,11,4] [] [] t152663 = true := by
  decide +kernel
def t152662 : CertTree := (.branch false t184695 [(3,t184696),(8,t184697)])
theorem t152662_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,3,11,0,4] [] [] t152662 = true := by
  dsimp only [t152662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184695_ok,t184696_ok,t184697_ok]
  decide +kernel
def t152661 : CertTree := (.conflictDup 2 4 5 7)
theorem t152661_ok : checkTreeNode 11 72 12 [1,6,2,11,5,10,3,0,0,4] [] [] t152661 = true := by
  decide +kernel
def t152660 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t152660_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,3,0,0,4] [11] [] t152660 = true := by
  decide +kernel
def t114548 : CertTree := (.branch false t152688 [(3,t152689),(5,t152690),(6,t152691)])
theorem t114548_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,0,3,10,5] [] [] t114548 = true := by
  dsimp only [t114548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152688_ok,t152689_ok,t152690_ok,t152691_ok]
  decide +kernel
def t114547 : CertTree := (.branch false t152684 [(3,t152685),(5,t152686),(8,t152687)])
theorem t114547_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,10,3,0,5] [] [] t114547 = true := by
  dsimp only [t114547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152684_ok,t152685_ok,t152686_ok,t152687_ok]
  decide +kernel
def t114546 : CertTree := (.branch false t152680 [(3,t152681),(6,t152682),(8,t152683)])
theorem t114546_ok : checkTreeNode 11 72 11 [1,6,2,0,4,10,0,3,0,5] [] [] t114546 = true := by
  dsimp only [t114546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152680_ok,t152681_ok,t152682_ok,t152683_ok]
  decide +kernel
def t114545 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t114545_ok : checkTreeNode 11 72 11 [1,6,2,10,4,0,0,3,0,5] [] [] t114545 = true := by
  decide +kernel
def t114544 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t114544_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,0,3,0,5] [10] [] t114544 = true := by
  decide +kernel
def t114543 : CertTree := (.branch false t152676 [(1,t152677),(4,t152678),(7,t152679)])
theorem t114543_ok : checkTreeNode 11 72 11 [1,0,2,6,0,7,3,0,5,4] [] [] t114543 = true := by
  dsimp only [t114543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152676_ok,t152677_ok,t152678_ok,t152679_ok]
  decide +kernel
def t114542 : CertTree := (.conflictDup 2 5 7 9)
theorem t114542_ok : checkTreeNode 11 72 11 [1,0,2,6,7,0,3,10,5,4] [] [] t114542 = true := by
  decide +kernel
def t114541 : CertTree := (.conflictDup 3 5 5 7)
theorem t114541_ok : checkTreeNode 11 72 11 [1,0,2,6,7,10,3,0,5,4] [] [] t114541 = true := by
  decide +kernel
def t114540 : CertTree := (.conflictDup 0 3 3 5)
theorem t114540_ok : checkTreeNode 11 72 11 [1,10,2,6,7,0,3,0,5,4] [] [] t114540 = true := by
  decide +kernel
def t114539 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114539_ok : checkTreeNode 11 72 11 [1,0,2,6,7,0,3,0,5,4] [10] [] t114539 = true := by
  decide +kernel
def t114538 : CertTree := (.branch false t152672 [(1,t152673),(4,t152674),(7,t152675)])
theorem t114538_ok : checkTreeNode 11 72 11 [1,0,2,7,0,5,3,0,6,4] [] [] t114538 = true := by
  dsimp only [t114538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152672_ok,t152673_ok,t152674_ok,t152675_ok]
  decide +kernel
def t114537 : CertTree := (.branch false t152668 [(3,t152669),(5,t152670),(7,t152671)])
theorem t114537_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,3,0,10,4] [] [] t114537 = true := by
  dsimp only [t114537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152668_ok,t152669_ok,t152670_ok,t152671_ok]
  decide +kernel
def t114536 : CertTree := (.branch false t152664 [(3,t152665),(5,t152666),(8,t152667)])
theorem t114536_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,3,10,0,4] [] [] t114536 = true := by
  dsimp only [t114536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152664_ok,t152665_ok,t152666_ok,t152667_ok]
  decide +kernel
def t114535 : CertTree := (.branch false t152660 [(3,t152661),(7,t152662),(8,t152663)])
theorem t114535_ok : checkTreeNode 11 72 11 [1,6,2,0,5,10,3,0,0,4] [] [] t114535 = true := by
  dsimp only [t114535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152660_ok,t152661_ok,t152662_ok,t152663_ok]
  decide +kernel
def t114534 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t114534_ok : checkTreeNode 11 72 11 [1,6,2,10,5,0,3,0,0,4] [] [] t114534 = true := by
  decide +kernel
def t114533 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t114533_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,3,0,0,4] [10] [] t114533 = true := by
  decide +kernel
def t114532 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114532_ok : checkTreeNode 11 72 11 [1,0,2,5,0,6,3,10,8,4] [] [] t114532 = true := by
  decide +kernel
def t114531 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t114531_ok : checkTreeNode 11 72 11 [1,0,2,5,10,6,3,0,8,4] [] [] t114531 = true := by
  decide +kernel
def t114530 : CertTree := (.conflictDup 1 3 8 10)
theorem t114530_ok : checkTreeNode 11 72 11 [1,10,2,5,0,6,3,0,8,4] [] [] t114530 = true := by
  decide +kernel
def t114529 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114529_ok : checkTreeNode 11 72 11 [1,0,2,5,0,6,3,0,8,4] [10] [] t114529 = true := by
  decide +kernel
def t75793 : CertTree := (.branch false t114544 [(3,t114545),(5,t114546),(6,t114547),(8,t114548)])
theorem t75793_ok : checkTreeNode 11 72 10 [1,6,2,0,4,0,0,3,0,5] [] [] t75793 = true := by
  dsimp only [t75793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114544_ok,t114545_ok,t114546_ok,t114547_ok,t114548_ok]
  decide +kernel
def t75792 : CertTree := (.conflictDup 6 8 8 10)
theorem t75792_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,9,3,5,7] [] [] t75792 = true := by
  decide +kernel
def t75791 : CertTree := (.conflictDup 2 5 7 10)
theorem t75791_ok : checkTreeNode 11 72 10 [1,0,2,9,4,6,0,3,5,7] [] [] t75791 = true := by
  decide +kernel
def t75790 : CertTree := (.conflictDup 0 3 8 10)
theorem t75790_ok : checkTreeNode 11 72 10 [1,9,2,0,4,6,0,3,5,7] [] [] t75790 = true := by
  decide +kernel
def t75789 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75789_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,0,3,5,7] [9] [] t75789 = true := by
  decide +kernel
def t75788 : CertTree := (.advance 5 7 t114543)
theorem t75788_ok : checkTreeNode 11 72 10 [1,0,2,6,0,7,3,0,5,4] [] [] t75788 = true := by
  dsimp only [t75788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114543_ok]
  decide +kernel
def t75787 : CertTree := (.branch false t114539 [(1,t114540),(5,t114541),(7,t114542)])
theorem t75787_ok : checkTreeNode 11 72 10 [1,0,2,6,7,0,3,0,5,4] [] [] t75787 = true := by
  dsimp only [t75787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114539_ok,t114540_ok,t114541_ok,t114542_ok]
  decide +kernel
def t75786 : CertTree := (.conflictDup 4 7 7 9)
theorem t75786_ok : checkTreeNode 11 72 10 [1,0,2,0,7,5,3,9,6,4] [] [] t75786 = true := by
  decide +kernel
def t75785 : CertTree := (.dual 10004 [(455,p 0x54a41c4a0c2505162882),(681,p 0x152907162882),(228,p 0x1529070e1882)] [])
theorem t75785_ok : checkTreeNode 11 72 10 [1,0,2,9,7,5,3,0,6,4] [] [] t75785 = true := by
  decide +kernel
def t75784 : CertTree := (.conflictDup 0 2 8 10)
theorem t75784_ok : checkTreeNode 11 72 10 [1,9,2,0,7,5,3,0,6,4] [] [] t75784 = true := by
  decide +kernel
def t75783 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75783_ok : checkTreeNode 11 72 10 [1,0,2,0,7,5,3,0,6,4] [9] [] t75783 = true := by
  decide +kernel
def t75782 : CertTree := (.advance 8 10 t114538)
theorem t75782_ok : checkTreeNode 11 72 10 [1,0,2,7,0,5,3,0,6,4] [] [] t75782 = true := by
  dsimp only [t75782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114538_ok]
  decide +kernel
def t75781 : CertTree := (.branch false t114533 [(3,t114534),(5,t114535),(7,t114536),(8,t114537)])
theorem t75781_ok : checkTreeNode 11 72 10 [1,6,2,0,5,0,3,0,0,4] [] [] t75781 = true := by
  dsimp only [t75781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114533_ok,t114534_ok,t114535_ok,t114536_ok,t114537_ok]
  decide +kernel
def t75780 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75780_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,3,9,6,4] [] [] t75780 = true := by
  decide +kernel
def t75779 : CertTree := (.dual 10004 [(455,p 0x54a41c4a0c2505162882),(681,p 0x152907162882),(228,p 0x1529070e1882)] [])
theorem t75779_ok : checkTreeNode 11 72 10 [1,0,2,5,9,8,3,0,6,4] [] [] t75779 = true := by
  decide +kernel
def t75778 : CertTree := (.conflictDup 0 2 8 10)
theorem t75778_ok : checkTreeNode 11 72 10 [1,9,2,5,0,8,3,0,6,4] [] [] t75778 = true := by
  decide +kernel
def t75777 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75777_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,3,0,6,4] [9] [] t75777 = true := by
  decide +kernel
def t75776 : CertTree := (.conflictDup 2 5 7 9)
theorem t75776_ok : checkTreeNode 11 72 10 [1,0,2,5,8,0,3,9,6,4] [] [] t75776 = true := by
  decide +kernel
def t75775 : CertTree := (.dual 10004 [(455,p 0x54a41c4a0c2505162882),(681,p 0x152907162882),(228,p 0x1529070e1882)] [])
theorem t75775_ok : checkTreeNode 11 72 10 [1,0,2,5,8,9,3,0,6,4] [] [] t75775 = true := by
  decide +kernel
def t75774 : CertTree := (.conflictDup 0 2 8 10)
theorem t75774_ok : checkTreeNode 11 72 10 [1,9,2,5,8,0,3,0,6,4] [] [] t75774 = true := by
  decide +kernel
def t75773 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t75773_ok : checkTreeNode 11 72 10 [1,0,2,5,8,0,3,0,6,4] [9] [] t75773 = true := by
  decide +kernel
def t75772 : CertTree := (.branch false t114529 [(1,t114530),(4,t114531),(7,t114532)])
theorem t75772_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,3,0,8,4] [] [] t75772 = true := by
  dsimp only [t75772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114529_ok,t114530_ok,t114531_ok,t114532_ok]
  decide +kernel
def t42863 : CertTree := (.advance 0 3 t75793)
theorem t42863_ok : checkTreeNode 11 72 9 [1,6,2,0,4,0,0,3,0,5] [] [] t42863 = true := by
  dsimp only [t42863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75793_ok]
  decide +kernel
def t42862 : CertTree := (.branch false t75789 [(1,t75790),(3,t75791),(6,t75792)])
theorem t42862_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,0,3,5,7] [] [] t42862 = true := by
  dsimp only [t42862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75789_ok,t75790_ok,t75791_ok,t75792_ok]
  decide +kernel
def t42861 : CertTree := (.conflictDup 5 7 8 10)
theorem t42861_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,8,3,7,6] [] [] t42861 = true := by
  decide +kernel
def t42860 : CertTree := (.conflictDup 2 4 7 9)
theorem t42860_ok : checkTreeNode 11 72 9 [1,0,2,8,4,5,0,3,7,6] [] [] t42860 = true := by
  decide +kernel
def t42859 : CertTree := (.conflictDup 1 3 7 9)
theorem t42859_ok : checkTreeNode 11 72 9 [1,8,2,0,4,5,0,3,7,6] [] [] t42859 = true := by
  decide +kernel
def t42858 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42858_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,0,3,7,6] [8] [] t42858 = true := by
  decide +kernel
def t42857 : CertTree := (.conflictDup 4 6 7 9)
theorem t42857_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,3,8,5,4] [] [] t42857 = true := by
  decide +kernel
def t42856 : CertTree := (.conflictDup 2 4 5 7)
theorem t42856_ok : checkTreeNode 11 72 9 [1,0,2,8,6,7,3,0,5,4] [] [] t42856 = true := by
  decide +kernel
def t42855 : CertTree := (.conflictDup 0 2 8 10)
theorem t42855_ok : checkTreeNode 11 72 9 [1,8,2,0,6,7,3,0,5,4] [] [] t42855 = true := by
  decide +kernel
def t42854 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42854_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,3,0,5,4] [8] [] t42854 = true := by
  decide +kernel
def t42853 : CertTree := (.advance 8 10 t75788)
theorem t42853_ok : checkTreeNode 11 72 9 [1,0,2,6,0,7,3,0,5,4] [] [] t42853 = true := by
  dsimp only [t42853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75788_ok]
  decide +kernel
def t42852 : CertTree := (.advance 8 10 t75787)
theorem t42852_ok : checkTreeNode 11 72 9 [1,0,2,6,7,0,3,0,5,4] [] [] t42852 = true := by
  dsimp only [t42852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75787_ok]
  decide +kernel
def t42851 : CertTree := (.branch false t75783 [(1,t75784),(3,t75785),(7,t75786)])
theorem t42851_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,3,0,6,4] [] [] t42851 = true := by
  dsimp only [t42851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75783_ok,t75784_ok,t75785_ok,t75786_ok]
  decide +kernel
def t42850 : CertTree := (.advance 2 4 t75782)
theorem t42850_ok : checkTreeNode 11 72 9 [1,0,2,7,0,5,3,0,6,4] [] [] t42850 = true := by
  dsimp only [t42850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75782_ok]
  decide +kernel
def t42849 : CertTree := (.conflictDup 2 5 7 9)
theorem t42849_ok : checkTreeNode 11 72 9 [1,0,2,7,5,0,3,8,6,4] [] [] t42849 = true := by
  decide +kernel
def t42848 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t42848_ok : checkTreeNode 11 72 9 [1,0,2,7,5,8,3,0,6,4] [] [] t42848 = true := by
  decide +kernel
def t42847 : CertTree := (.conflictDup 1 3 8 10)
theorem t42847_ok : checkTreeNode 11 72 9 [1,8,2,7,5,0,3,0,6,4] [] [] t42847 = true := by
  decide +kernel
def t42846 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t42846_ok : checkTreeNode 11 72 9 [1,0,2,7,5,0,3,0,6,4] [8] [] t42846 = true := by
  decide +kernel
def t42845 : CertTree := (.advance 0 3 t75781)
theorem t42845_ok : checkTreeNode 11 72 9 [1,6,2,0,5,0,3,0,0,4] [] [] t42845 = true := by
  dsimp only [t42845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75781_ok]
  decide +kernel
def t42844 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t42844_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,3,8,6,4] [] [] t42844 = true := by
  decide +kernel
def t42843 : CertTree := (.branch false t75777 [(1,t75778),(4,t75779),(7,t75780)])
theorem t42843_ok : checkTreeNode 11 72 9 [1,0,2,5,0,8,3,0,6,4] [] [] t42843 = true := by
  dsimp only [t42843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75777_ok,t75778_ok,t75779_ok,t75780_ok]
  decide +kernel
def t42842 : CertTree := (.branch false t75773 [(1,t75774),(5,t75775),(7,t75776)])
theorem t42842_ok : checkTreeNode 11 72 9 [1,0,2,5,8,0,3,0,6,4] [] [] t42842 = true := by
  dsimp only [t42842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75773_ok,t75774_ok,t75775_ok,t75776_ok]
  decide +kernel
def t42841 : CertTree := (.conflictDup 1 3 8 10)
theorem t42841_ok : checkTreeNode 11 72 9 [1,8,2,5,0,0,3,0,6,4] [] [] t42841 = true := by
  decide +kernel
def t42840 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t42840_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,3,0,6,4] [8] [] t42840 = true := by
  decide +kernel
def t42839 : CertTree := (.advance 5 7 t75772)
theorem t42839_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,3,0,8,4] [] [] t42839 = true := by
  dsimp only [t42839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75772_ok]
  decide +kernel
def t42838 : CertTree := (.dual 10002 [(1167,p 0x54a4a0524e25261e314818a3122082),(166,p 0x2a525025271e314818a3122082),(334,p 0x2a4a5018a5122082)] [])
theorem t42838_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,3,8,0,4] [] [] t42838 = true := by
  decide +kernel
def t42837 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t42837_ok : checkTreeNode 11 72 9 [1,0,2,5,8,6,3,0,0,4] [] [] t42837 = true := by
  decide +kernel
def t42836 : CertTree := (.conflictDup 0 2 5 7)
theorem t42836_ok : checkTreeNode 11 72 9 [1,8,2,5,0,6,3,0,0,4] [] [] t42836 = true := by
  decide +kernel
def t42835 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t42835_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,3,0,0,4] [8] [] t42835 = true := by
  decide +kernel
def t20644 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20644_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,7,3,6,5] [] [] t20644 = true := by
  decide +kernel
def t20643 : CertTree := (.conflictDup 4 6 8 10)
theorem t20643_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,0,3,6,5] [] [] t20643 = true := by
  decide +kernel
def t20642 : CertTree := (.conflictDup 3 5 8 10)
theorem t20642_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,0,3,6,5] [] [] t20642 = true := by
  decide +kernel
def t20641 : CertTree := (.conflictDup 1 3 7 9)
theorem t20641_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,0,3,6,5] [] [] t20641 = true := by
  decide +kernel
def t20640 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20640_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,0,3,6,5] [7] [] t20640 = true := by
  decide +kernel
def t20639 : CertTree := (.conflictDup 4 6 7 9)
theorem t20639_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,3,7,5] [] [] t20639 = true := by
  decide +kernel
def t20638 : CertTree := (.conflictDup 4 6 6 8)
theorem t20638_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,7,3,0,5] [] [] t20638 = true := by
  decide +kernel
def t20637 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t20637_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,0,3,0,5] [] [] t20637 = true := by
  decide +kernel
def t20636 : CertTree := (.conflictDup 0 3 4 6)
theorem t20636_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,0,3,0,5] [] [] t20636 = true := by
  decide +kernel
def t20635 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20635_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,3,0,5] [7] [] t20635 = true := by
  decide +kernel
def t20634 : CertTree := (.advance 1 3 t42863)
theorem t20634_ok : checkTreeNode 11 72 8 [1,6,2,0,4,0,0,3,0,5] [] [] t20634 = true := by
  dsimp only [t20634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42863_ok]
  decide +kernel
def t20633 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20633_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,7,3,5,6] [] [] t20633 = true := by
  decide +kernel
def t20632 : CertTree := (.conflictDup 4 6 8 10)
theorem t20632_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,0,3,5,6] [] [] t20632 = true := by
  decide +kernel
def t20631 : CertTree := (.conflictDup 3 5 8 10)
theorem t20631_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,0,3,5,6] [] [] t20631 = true := by
  decide +kernel
def t20630 : CertTree := (.conflictDup 0 2 7 9)
theorem t20630_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,0,3,5,6] [] [] t20630 = true := by
  decide +kernel
def t20629 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20629_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,0,3,5,6] [7] [] t20629 = true := by
  decide +kernel
def t20628 : CertTree := (.advance 7 9 t42862)
theorem t20628_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,3,5,7] [] [] t20628 = true := by
  dsimp only [t20628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42862_ok]
  decide +kernel
def t20627 : CertTree := (.conflictDup 4 6 6 8)
theorem t20627_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,7,3,5,0] [] [] t20627 = true := by
  decide +kernel
def t20626 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t20626_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,0,3,5,0] [] [] t20626 = true := by
  decide +kernel
def t20625 : CertTree := (.conflictDup 0 2 7 9)
theorem t20625_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,0,3,5,0] [] [] t20625 = true := by
  decide +kernel
def t20624 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20624_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,3,5,0] [7] [] t20624 = true := by
  decide +kernel
def t20623 : CertTree := (.branch false t42858 [(1,t42859),(3,t42860),(6,t42861)])
theorem t20623_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,0,3,7,6] [] [] t20623 = true := by
  dsimp only [t20623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42858_ok,t42859_ok,t42860_ok,t42861_ok]
  decide +kernel
def t20622 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t20622_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,7,3,0,6] [] [] t20622 = true := by
  decide +kernel
def t20621 : CertTree := (.conflictDup 2 4 4 6)
theorem t20621_ok : checkTreeNode 11 72 8 [1,0,2,7,4,5,0,3,0,6] [] [] t20621 = true := by
  decide +kernel
def t20620 : CertTree := (.conflictDup 1 3 4 6)
theorem t20620_ok : checkTreeNode 11 72 8 [1,7,2,0,4,5,0,3,0,6] [] [] t20620 = true := by
  decide +kernel
def t20619 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20619_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,0,3,0,6] [7] [] t20619 = true := by
  decide +kernel
def t20618 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20618_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,3,7,5,4] [] [] t20618 = true := by
  decide +kernel
def t20617 : CertTree := (.branch false t42854 [(1,t42855),(3,t42856),(7,t42857)])
theorem t20617_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,3,0,5,4] [] [] t20617 = true := by
  dsimp only [t20617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42854_ok,t42855_ok,t42856_ok,t42857_ok]
  decide +kernel
def t20616 : CertTree := (.conflictDup 2 4 8 10)
theorem t20616_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,3,0,5,4] [] [] t20616 = true := by
  decide +kernel
def t20615 : CertTree := (.conflictDup 1 3 8 10)
theorem t20615_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,3,0,5,4] [] [] t20615 = true := by
  decide +kernel
def t20614 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20614_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,3,0,5,4] [7] [] t20614 = true := by
  decide +kernel
def t20613 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t20613_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,3,7,5,4] [] [] t20613 = true := by
  decide +kernel
def t20612 : CertTree := (.advance 2 4 t42853)
theorem t20612_ok : checkTreeNode 11 72 8 [1,0,2,6,0,7,3,0,5,4] [] [] t20612 = true := by
  dsimp only [t20612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42853_ok]
  decide +kernel
def t20611 : CertTree := (.advance 2 4 t42852)
theorem t20611_ok : checkTreeNode 11 72 8 [1,0,2,6,7,0,3,0,5,4] [] [] t20611 = true := by
  dsimp only [t20611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42852_ok]
  decide +kernel
def t20610 : CertTree := (.conflictDup 1 3 8 10)
theorem t20610_ok : checkTreeNode 11 72 8 [1,7,2,6,0,0,3,0,5,4] [] [] t20610 = true := by
  decide +kernel
def t20609 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t20609_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,3,0,5,4] [7] [] t20609 = true := by
  decide +kernel
def t20608 : CertTree := (.conflictDup 6 8 8 10)
theorem t20608_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,3,7,6,4] [] [] t20608 = true := by
  decide +kernel
def t20607 : CertTree := (.advance 5 7 t42851)
theorem t20607_ok : checkTreeNode 11 72 8 [1,0,2,0,7,5,3,0,6,4] [] [] t20607 = true := by
  dsimp only [t20607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42851_ok]
  decide +kernel
def t20606 : CertTree := (.advance 5 7 t42850)
theorem t20606_ok : checkTreeNode 11 72 8 [1,0,2,7,0,5,3,0,6,4] [] [] t20606 = true := by
  dsimp only [t20606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42850_ok]
  decide +kernel
def t20605 : CertTree := (.conflictDup 0 3 8 10)
theorem t20605_ok : checkTreeNode 11 72 8 [1,7,2,0,0,5,3,0,6,4] [] [] t20605 = true := by
  decide +kernel
def t20604 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t20604_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,3,0,6,4] [7] [] t20604 = true := by
  decide +kernel
def t20603 : CertTree := (.conflictDup 4 6 8 10)
theorem t20603_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,3,0,7,4] [] [] t20603 = true := by
  decide +kernel
def t20602 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20602_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,3,7,0,4] [] [] t20602 = true := by
  decide +kernel
def t20601 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t20601_ok : checkTreeNode 11 72 8 [1,0,2,7,6,5,3,0,0,4] [] [] t20601 = true := by
  decide +kernel
def t20600 : CertTree := (.conflictDup 0 2 5 7)
theorem t20600_ok : checkTreeNode 11 72 8 [1,7,2,0,6,5,3,0,0,4] [] [] t20600 = true := by
  decide +kernel
def t20599 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20599_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,3,0,0,4] [7] [] t20599 = true := by
  decide +kernel
def t20598 : CertTree := (.conflictDup 6 8 8 10)
theorem t20598_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,3,7,6,4] [] [] t20598 = true := by
  decide +kernel
def t20597 : CertTree := (.conflictDup 5 7 8 10)
theorem t20597_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,3,0,6,4] [] [] t20597 = true := by
  decide +kernel
def t20596 : CertTree := (.branch false t42846 [(1,t42847),(5,t42848),(7,t42849)])
theorem t20596_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,3,0,6,4] [] [] t20596 = true := by
  dsimp only [t20596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42846_ok,t42847_ok,t42848_ok,t42849_ok]
  decide +kernel
def t20595 : CertTree := (.conflictDup 0 3 8 10)
theorem t20595_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,3,0,6,4] [] [] t20595 = true := by
  decide +kernel
def t20594 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20594_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,3,0,6,4] [7] [] t20594 = true := by
  decide +kernel
def t20593 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20593_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,3,6,7,4] [] [] t20593 = true := by
  decide +kernel
def t20592 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20592_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,3,6,0,4] [] [] t20592 = true := by
  decide +kernel
def t20591 : CertTree := (.conflictDup 2 4 6 8)
theorem t20591_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,3,6,0,4] [] [] t20591 = true := by
  decide +kernel
def t20590 : CertTree := (.conflictDup 1 3 6 8)
theorem t20590_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,3,6,0,4] [] [] t20590 = true := by
  decide +kernel
def t20589 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20589_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,3,6,0,4] [7] [] t20589 = true := by
  decide +kernel
def t20588 : CertTree := (.conflictDup 4 6 8 10)
theorem t20588_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,3,0,7,4] [] [] t20588 = true := by
  decide +kernel
def t20587 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20587_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,3,7,0,4] [] [] t20587 = true := by
  decide +kernel
def t20586 : CertTree := (.conflictDup 2 4 5 7)
theorem t20586_ok : checkTreeNode 11 72 8 [1,0,2,7,5,6,3,0,0,4] [] [] t20586 = true := by
  decide +kernel
def t20585 : CertTree := (.conflictDup 1 3 5 7)
theorem t20585_ok : checkTreeNode 11 72 8 [1,7,2,0,5,6,3,0,0,4] [] [] t20585 = true := by
  decide +kernel
def t20584 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20584_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,3,0,0,4] [7] [] t20584 = true := by
  decide +kernel
def t20583 : CertTree := (.advance 1 3 t42845)
theorem t20583_ok : checkTreeNode 11 72 8 [1,6,2,0,5,0,3,0,0,4] [] [] t20583 = true := by
  dsimp only [t20583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42845_ok]
  decide +kernel
def t20582 : CertTree := (.branch false t42840 [(1,t42841),(4,t42842),(5,t42843),(7,t42844)])
theorem t20582_ok : checkTreeNode 11 72 8 [1,0,2,5,0,0,3,0,6,4] [] [] t20582 = true := by
  dsimp only [t20582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42840_ok,t42841_ok,t42842_ok,t42843_ok,t42844_ok]
  decide +kernel
def t20581 : CertTree := (.branch false t42835 [(1,t42836),(4,t42837),(7,t42838),(8,t42839)])
theorem t20581_ok : checkTreeNode 11 72 8 [1,0,2,5,0,6,3,0,0,4] [] [] t20581 = true := by
  dsimp only [t20581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42835_ok,t42836_ok,t42837_ok,t42838_ok,t42839_ok]
  decide +kernel
def t7515 : CertTree := (.branch false t20640 [(1,t20641),(3,t20642),(5,t20643),(6,t20644)])
theorem t7515_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,3,6,5] [] [] t7515 = true := by
  dsimp only [t7515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20640_ok,t20641_ok,t20642_ok,t20643_ok,t20644_ok]
  decide +kernel
def t7514 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t7514_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,6,3,0,5] [] [] t7514 = true := by
  decide +kernel
def t7513 : CertTree := (.branch false t20635 [(1,t20636),(3,t20637),(6,t20638),(8,t20639)])
theorem t7513_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,0,3,0,5] [] [] t7513 = true := by
  dsimp only [t7513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20635_ok,t20636_ok,t20637_ok,t20638_ok,t20639_ok]
  decide +kernel
def t7512 : CertTree := (.dual 10000 [(833,p 0xa949415448314398818c3162882),(417,p 0xa9494153c7314318818c3162882)] [])
theorem t7512_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,0,3,0,5] [] [] t7512 = true := by
  decide +kernel
def t7511 : CertTree := (.advance 0 2 t20634)
theorem t7511_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,0,3,0,5] [] [] t7511 = true := by
  dsimp only [t7511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20634_ok]
  decide +kernel
def t7510 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t7510_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,3,0,5] [6] [] t7510 = true := by
  decide +kernel
def t7509 : CertTree := (.branch false t20629 [(1,t20630),(3,t20631),(5,t20632),(6,t20633)])
theorem t7509_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,3,5,6] [] [] t7509 = true := by
  dsimp only [t7509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20629_ok,t20630_ok,t20631_ok,t20632_ok,t20633_ok]
  decide +kernel
def t7508 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7508_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,6,3,5,0] [] [] t7508 = true := by
  decide +kernel
def t7507 : CertTree := (.branch false t20624 [(1,t20625),(3,t20626),(6,t20627),(9,t20628)])
theorem t7507_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,0,3,5,0] [] [] t7507 = true := by
  dsimp only [t7507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20624_ok,t20625_ok,t20626_ok,t20627_ok,t20628_ok]
  decide +kernel
def t7506 : CertTree := (.conflictDup 2 4 7 9)
theorem t7506_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,0,3,5,0] [] [] t7506 = true := by
  decide +kernel
def t7505 : CertTree := (.conflictDup 1 3 7 9)
theorem t7505_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,0,3,5,0] [] [] t7505 = true := by
  decide +kernel
def t7504 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t7504_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,3,5,0] [6] [] t7504 = true := by
  decide +kernel
def t7503 : CertTree := (.branch false t20619 [(1,t20620),(3,t20621),(6,t20622),(8,t20623)])
theorem t7503_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,3,0,6] [] [] t7503 = true := by
  dsimp only [t7503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20619_ok,t20620_ok,t20621_ok,t20622_ok,t20623_ok]
  decide +kernel
def t7502 : CertTree := (.conflictDup 4 6 7 9)
theorem t7502_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,3,6,0] [] [] t7502 = true := by
  decide +kernel
def t7501 : CertTree := (.conflictDup 4 6 6 8)
theorem t7501_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,6,3,0,0] [] [] t7501 = true := by
  decide +kernel
def t7500 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t7500_ok : checkTreeNode 11 72 7 [1,0,2,6,4,5,0,3,0,0] [] [] t7500 = true := by
  decide +kernel
def t7499 : CertTree := (.conflictDup 0 3 4 6)
theorem t7499_ok : checkTreeNode 11 72 7 [1,6,2,0,4,5,0,3,0,0] [] [] t7499 = true := by
  decide +kernel
def t7498 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t7498_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,3,0,0] [6] [] t7498 = true := by
  decide +kernel
def t7497 : CertTree := (.conflictDup 6 8 8 10)
theorem t7497_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,3,6,5,4] [] [] t7497 = true := by
  decide +kernel
def t7496 : CertTree := (.conflictDup 5 7 8 10)
theorem t7496_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,3,0,5,4] [] [] t7496 = true := by
  decide +kernel
def t7495 : CertTree := (.branch false t20614 [(1,t20615),(3,t20616),(5,t20617),(7,t20618)])
theorem t7495_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,3,0,5,4] [] [] t7495 = true := by
  dsimp only [t7495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20614_ok,t20615_ok,t20616_ok,t20617_ok,t20618_ok]
  decide +kernel
def t7494 : CertTree := (.branch false t20609 [(1,t20610),(4,t20611),(5,t20612),(7,t20613)])
theorem t7494_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,3,0,5,4] [] [] t7494 = true := by
  dsimp only [t7494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20609_ok,t20610_ok,t20611_ok,t20612_ok,t20613_ok]
  decide +kernel
def t7493 : CertTree := (.conflictDup 0 3 8 10)
theorem t7493_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,3,0,5,4] [] [] t7493 = true := by
  decide +kernel
def t7492 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t7492_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,3,0,5,4] [6] [] t7492 = true := by
  decide +kernel
def t7491 : CertTree := (.branch false t20604 [(1,t20605),(3,t20606),(4,t20607),(7,t20608)])
theorem t7491_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,3,0,6,4] [] [] t7491 = true := by
  dsimp only [t7491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20604_ok,t20605_ok,t20606_ok,t20607_ok,t20608_ok]
  decide +kernel
def t7490 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t7490_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,3,6,0,4] [] [] t7490 = true := by
  decide +kernel
def t7489 : CertTree := (.branch false t20599 [(1,t20600),(3,t20601),(7,t20602),(8,t20603)])
theorem t7489_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,3,0,0,4] [] [] t7489 = true := by
  dsimp only [t7489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20599_ok,t20600_ok,t20601_ok,t20602_ok,t20603_ok]
  decide +kernel
def t7488 : CertTree := (.conflictDup 2 4 5 7)
theorem t7488_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,3,0,0,4] [] [] t7488 = true := by
  decide +kernel
def t7487 : CertTree := (.conflictDup 1 3 5 7)
theorem t7487_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,3,0,0,4] [] [] t7487 = true := by
  decide +kernel
def t7486 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t7486_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,3,0,0,4] [6] [] t7486 = true := by
  decide +kernel
def t7485 : CertTree := (.branch false t20594 [(1,t20595),(3,t20596),(5,t20597),(7,t20598)])
theorem t7485_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,3,0,6,4] [] [] t7485 = true := by
  dsimp only [t7485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20594_ok,t20595_ok,t20596_ok,t20597_ok,t20598_ok]
  decide +kernel
def t7484 : CertTree := (.branch false t20589 [(1,t20590),(3,t20591),(5,t20592),(8,t20593)])
theorem t7484_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,3,6,0,4] [] [] t7484 = true := by
  dsimp only [t7484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20589_ok,t20590_ok,t20591_ok,t20592_ok,t20593_ok]
  decide +kernel
def t7483 : CertTree := (.branch false t20584 [(1,t20585),(3,t20586),(7,t20587),(8,t20588)])
theorem t7483_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,3,0,0,4] [] [] t7483 = true := by
  dsimp only [t7483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20584_ok,t20585_ok,t20586_ok,t20587_ok,t20588_ok]
  decide +kernel
def t7482 : CertTree := (.dual 20 [(1,p 0xaaa520e44731439881cc3162882),(1,p 0x555290722398a18c4122082),(1,p 0x55529071e398a18c4122082),(2,p 0x4a52)] [])
theorem t7482_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,3,0,0,4] [] [] t7482 = true := by
  decide +kernel
def t7481 : CertTree := (.advance 0 2 t20583)
theorem t7481_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,3,0,0,4] [] [] t7481 = true := by
  dsimp only [t7481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20583_ok]
  decide +kernel
def t7480 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t7480_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,3,0,0,4] [6] [] t7480 = true := by
  decide +kernel
def t7479 : CertTree := (.advance 2 4 t20582)
theorem t7479_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,3,0,6,4] [] [] t7479 = true := by
  dsimp only [t7479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20582_ok]
  decide +kernel
def t7478 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t7478_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,3,6,0,4] [] [] t7478 = true := by
  decide +kernel
def t7477 : CertTree := (.advance 2 4 t20581)
theorem t7477_ok : checkTreeNode 11 72 7 [1,0,2,5,0,6,3,0,0,4] [] [] t7477 = true := by
  dsimp only [t7477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20581_ok]
  decide +kernel
def t7476 : CertTree := (.dual 20 [(1,p 0xaaa520e44731439881cc3162882),(1,p 0x555290722398a18c4122082),(1,p 0x55529071e398a18c4122082),(2,p 0x4a52)] [])
theorem t7476_ok : checkTreeNode 11 72 7 [1,0,2,5,6,0,3,0,0,4] [] [] t7476 = true := by
  decide +kernel
def t7475 : CertTree := (.conflictDup 0 2 2 4)
theorem t7475_ok : checkTreeNode 11 72 7 [1,6,2,5,0,0,3,0,0,4] [] [] t7475 = true := by
  decide +kernel
def t7474 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t7474_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,3,0,0,4] [6] [] t7474 = true := by
  decide +kernel
def t2150 : CertTree := (.branch false t7510 [(1,t7511),(3,t7512),(5,t7513),(6,t7514),(8,t7515)])
theorem t2150_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,3,0,5] [] [] t2150 = true := by
  dsimp only [t2150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7510_ok,t7511_ok,t7512_ok,t7513_ok,t7514_ok,t7515_ok]
  decide +kernel
def t2149 : CertTree := (.branch false t7504 [(1,t7505),(3,t7506),(5,t7507),(6,t7508),(9,t7509)])
theorem t2149_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,3,5,0] [] [] t2149 = true := by
  dsimp only [t2149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7504_ok,t7505_ok,t7506_ok,t7507_ok,t7508_ok,t7509_ok]
  decide +kernel
def t2148 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t2148_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,5,3,0,0] [] [] t2148 = true := by
  decide +kernel
def t2147 : CertTree := (.branch false t7498 [(1,t7499),(3,t7500),(6,t7501),(8,t7502),(9,t7503)])
theorem t2147_ok : checkTreeNode 11 72 6 [1,0,2,0,4,5,0,3,0,0] [] [] t2147 = true := by
  dsimp only [t2147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7498_ok,t7499_ok,t7500_ok,t7501_ok,t7502_ok,t7503_ok]
  decide +kernel
def t2146 : CertTree := (.dual 10002 [(833,p 0x2aa949415447314318818c3122082),(834,p 0x1554a4a09a2318a18c4122082),(416,p 0xaa64a50)] [])
theorem t2146_ok : checkTreeNode 11 72 6 [1,0,2,5,4,0,0,3,0,0] [] [] t2146 = true := by
  decide +kernel
def t2145 : CertTree := (.dual 10002 [(1429,p 0x2aa94941344631458a41842082102),(1428,p 0xaa64a504463182108),(2857,p 0xa528318c),(1429,p 0x5294)] [])
theorem t2145_ok : checkTreeNode 11 72 6 [1,5,2,0,4,0,0,3,0,0] [] [] t2145 = true := by
  decide +kernel
def t2144 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t2144_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,3,0,0] [5] [] t2144 = true := by
  decide +kernel
def t2143 : CertTree := (.branch false t7492 [(1,t7493),(3,t7494),(4,t7495),(5,t7496),(7,t7497)])
theorem t2143_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,3,0,5,4] [] [] t2143 = true := by
  dsimp only [t2143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7492_ok,t7493_ok,t7494_ok,t7495_ok,t7496_ok,t7497_ok]
  decide +kernel
def t2142 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t2142_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,3,5,0,4] [] [] t2142 = true := by
  decide +kernel
def t2141 : CertTree := (.branch false t7486 [(1,t7487),(3,t7488),(4,t7489),(7,t7490),(8,t7491)])
theorem t2141_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,3,0,0,4] [] [] t2141 = true := by
  dsimp only [t2141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7486_ok,t7487_ok,t7488_ok,t7489_ok,t7490_ok,t7491_ok]
  decide +kernel
def t2140 : CertTree := (.branch false t7480 [(1,t7481),(3,t7482),(5,t7483),(7,t7484),(8,t7485)])
theorem t2140_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,3,0,0,4] [] [] t2140 = true := by
  dsimp only [t2140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7480_ok,t7481_ok,t7482_ok,t7483_ok,t7484_ok,t7485_ok]
  decide +kernel
def t2139 : CertTree := (.branch false t7474 [(1,t7475),(4,t7476),(5,t7477),(7,t7478),(8,t7479)])
theorem t2139_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,3,0,0,4] [] [] t2139 = true := by
  dsimp only [t2139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7474_ok,t7475_ok,t7476_ok,t7477_ok,t7478_ok,t7479_ok]
  decide +kernel
def t2138 : CertTree := (.dual 2 [(1,p 0x55121071e5922106),(1,p 0x294a)] [])
theorem t2138_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,3,0,0,4] [] [] t2138 = true := by
  decide +kernel
def t2137 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t2137_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,3,0,0,4] [5] [] t2137 = true := by
  decide +kernel
def t427 : CertTree := (.branch false t2144 [(1,t2145),(3,t2146),(5,t2147),(6,t2148),(8,t2149),(9,t2150)])
theorem t427_ok : checkTreeNode 11 72 5 [1,0,2,0,4,0,0,3,0,0] [] [] t427 = true := by
  dsimp only [t427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2144_ok,t2145_ok,t2146_ok,t2147_ok,t2148_ok,t2149_ok,t2150_ok]
  decide +kernel
def t426 : CertTree := (.dual 10002 [(833,p 0x55529282a99a314818a3122082),(834,p 0x55529282689a314814a3122082)] [])
theorem t426_ok : checkTreeNode 11 72 5 [1,0,2,4,0,0,0,3,0,0] [] [] t426 = true := by
  decide +kernel
def t425 : CertTree := (.dual 8 [(1,p 0x55529282279a58a41842082102),(1,p 0x54a4a489e6922106),(2,p 0x5494a479a294a),(1,p 0x5294)] [])
theorem t425_ok : checkTreeNode 11 72 5 [1,4,2,0,0,0,0,3,0,0] [] [] t425 = true := by
  decide +kernel
def t424 : CertTree := (.dual 30 [(1,p 0xaaa525055544f1883162882),(2,p 0xaaa52505513cd1483122082),(2,p 0x2aa94940f3cd14840e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t424_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,0,3,0,0] [4] [] t424 = true := by
  decide +kernel
def t423 : CertTree := (.branch false t2137 [(1,t2138),(3,t2139),(4,t2140),(5,t2141),(7,t2142),(8,t2143)])
theorem t423_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,3,0,0,4] [] [] t423 = true := by
  dsimp only [t423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2137_ok,t2138_ok,t2139_ok,t2140_ok,t2141_ok,t2142_ok,t2143_ok]
  decide +kernel
end Pure11L72
