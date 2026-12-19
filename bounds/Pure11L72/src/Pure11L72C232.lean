import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227897 : CertTree := (.conflictDup 2 4 6 10)
theorem t227897_ok : checkTreeNode 11 72 16 [6,1,15,12,4,5,14,3,8,2] [] [] t227897 = true := by
  decide +kernel
def t227896 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227896_ok : checkTreeNode 11 72 16 [6,1,0,12,4,5,14,3,8,2] [15] [] t227896 = true := by
  decide +kernel
def t227895 : CertTree := (.conflictDup 0 4 6 10)
theorem t227895_ok : checkTreeNode 11 72 16 [6,1,15,5,4,12,14,3,8,2] [] [] t227895 = true := by
  decide +kernel
def t227894 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227894_ok : checkTreeNode 11 72 16 [6,1,0,5,4,12,14,3,8,2] [15] [] t227894 = true := by
  decide +kernel
def t224717 : CertTree := (.branch false t227896 [(2,t227897)])
theorem t224717_ok : checkTreeNode 11 72 15 [6,1,0,12,4,5,14,3,8,2] [] [] t224717 = true := by
  dsimp only [t224717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227896_ok,t227897_ok]
  decide +kernel
def t224716 : CertTree := (.conflictDup 0 3 3 6)
theorem t224716_ok : checkTreeNode 11 72 15 [6,1,14,12,4,5,0,3,8,2] [] [] t224716 = true := by
  decide +kernel
def t224715 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t224715_ok : checkTreeNode 11 72 15 [6,1,0,12,4,5,0,3,8,2] [14] [] t224715 = true := by
  decide +kernel
def t224714 : CertTree := (.conflictDup 3 6 6 9)
theorem t224714_ok : checkTreeNode 11 72 15 [6,1,0,5,4,14,12,3,8,2] [] [] t224714 = true := by
  decide +kernel
def t224713 : CertTree := (.conflictDup 2 5 6 9)
theorem t224713_ok : checkTreeNode 11 72 15 [6,1,14,5,4,0,12,3,8,2] [] [] t224713 = true := by
  decide +kernel
def t224712 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224712_ok : checkTreeNode 11 72 15 [6,1,0,5,4,0,12,3,8,2] [14] [] t224712 = true := by
  decide +kernel
def t224711 : CertTree := (.branch false t227894 [(2,t227895)])
theorem t224711_ok : checkTreeNode 11 72 15 [6,1,0,5,4,12,14,3,8,2] [] [] t224711 = true := by
  dsimp only [t224711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227894_ok,t227895_ok]
  decide +kernel
def t224710 : CertTree := (.conflictDup 0 3 3 6)
theorem t224710_ok : checkTreeNode 11 72 15 [6,1,14,5,4,12,0,3,8,2] [] [] t224710 = true := by
  decide +kernel
def t224709 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t224709_ok : checkTreeNode 11 72 15 [6,1,0,5,4,12,0,3,8,2] [14] [] t224709 = true := by
  decide +kernel
def t224708 : CertTree := (.conflictDup 3 6 6 10)
theorem t224708_ok : checkTreeNode 11 72 15 [6,1,0,5,4,14,8,3,10,2] [] [] t224708 = true := by
  decide +kernel
def t224707 : CertTree := (.conflictDup 1 3 7 10)
theorem t224707_ok : checkTreeNode 11 72 15 [6,1,14,5,4,0,8,3,10,2] [] [] t224707 = true := by
  decide +kernel
def t224706 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224706_ok : checkTreeNode 11 72 15 [6,1,0,5,4,0,8,3,10,2] [14] [] t224706 = true := by
  decide +kernel
def t217484 : CertTree := (.branch false t224715 [(2,t224716),(6,t224717)])
theorem t217484_ok : checkTreeNode 11 72 14 [6,1,0,12,4,5,0,3,8,2] [] [] t217484 = true := by
  dsimp only [t217484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224715_ok,t224716_ok,t224717_ok]
  decide +kernel
def t217483 : CertTree := (.branch false t224712 [(2,t224713),(5,t224714)])
theorem t217483_ok : checkTreeNode 11 72 14 [6,1,0,5,4,0,12,3,8,2] [] [] t217483 = true := by
  dsimp only [t217483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224712_ok,t224713_ok,t224714_ok]
  decide +kernel
def t217482 : CertTree := (.branch false t224709 [(2,t224710),(6,t224711)])
theorem t217482_ok : checkTreeNode 11 72 14 [6,1,0,5,4,12,0,3,8,2] [] [] t217482 = true := by
  dsimp only [t217482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224709_ok,t224710_ok,t224711_ok]
  decide +kernel
def t217481 : CertTree := (.branch false t224706 [(2,t224707),(5,t224708)])
theorem t217481_ok : checkTreeNode 11 72 14 [6,1,0,5,4,0,8,3,10,2] [] [] t217481 = true := by
  dsimp only [t217481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224706_ok,t224707_ok,t224708_ok]
  decide +kernel
def t202807 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t202807_ok : checkTreeNode 11 72 13 [6,1,0,0,4,5,12,3,8,2] [] [] t202807 = true := by
  decide +kernel
def t202806 : CertTree := (.advance 7 10 t217484)
theorem t202806_ok : checkTreeNode 11 72 13 [6,1,0,12,4,5,0,3,8,2] [] [] t202806 = true := by
  dsimp only [t202806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217484_ok]
  decide +kernel
def t202805 : CertTree := (.conflictDup 1 3 7 10)
theorem t202805_ok : checkTreeNode 11 72 13 [6,1,12,0,4,5,0,3,8,2] [] [] t202805 = true := by
  decide +kernel
def t202804 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t202804_ok : checkTreeNode 11 72 13 [6,1,0,0,4,5,0,3,8,2] [12] [] t202804 = true := by
  decide +kernel
def t202803 : CertTree := (.advance 7 10 t217483)
theorem t202803_ok : checkTreeNode 11 72 13 [6,1,0,5,4,0,12,3,8,2] [] [] t202803 = true := by
  dsimp only [t202803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217483_ok]
  decide +kernel
def t202802 : CertTree := (.advance 7 10 t217482)
theorem t202802_ok : checkTreeNode 11 72 13 [6,1,0,5,4,12,0,3,8,2] [] [] t202802 = true := by
  dsimp only [t202802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217482_ok]
  decide +kernel
def t202801 : CertTree := (.conflictDup 1 3 7 10)
theorem t202801_ok : checkTreeNode 11 72 13 [6,1,12,5,4,0,0,3,8,2] [] [] t202801 = true := by
  decide +kernel
def t202800 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t202800_ok : checkTreeNode 11 72 13 [6,1,0,5,4,0,0,3,8,2] [12] [] t202800 = true := by
  decide +kernel
def t202799 : CertTree := (.advance 7 9 t217481)
theorem t202799_ok : checkTreeNode 11 72 13 [6,1,0,5,4,0,8,3,10,2] [] [] t202799 = true := by
  dsimp only [t202799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217481_ok]
  decide +kernel
def t202798 : CertTree := (.conflictDup 0 3 8 10)
theorem t202798_ok : checkTreeNode 11 72 13 [5,1,8,0,4,11,7,3,12,2] [] [] t202798 = true := by
  decide +kernel
def t202797 : CertTree := (.conflictDup 1 4 5 8)
theorem t202797_ok : checkTreeNode 11 72 13 [5,1,8,12,4,11,7,3,0,2] [] [] t202797 = true := by
  decide +kernel
def t202796 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202796_ok : checkTreeNode 11 72 13 [5,1,8,0,4,11,7,3,0,2] [12] [] t202796 = true := by
  decide +kernel
def t202795 : CertTree := (.conflictDup 0 3 8 10)
theorem t202795_ok : checkTreeNode 11 72 13 [5,1,8,0,4,7,10,3,12,2] [] [] t202795 = true := by
  decide +kernel
def t202794 : CertTree := (.conflictDup 2 4 5 8)
theorem t202794_ok : checkTreeNode 11 72 13 [5,1,8,12,4,7,10,3,0,2] [] [] t202794 = true := by
  decide +kernel
def t202793 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202793_ok : checkTreeNode 11 72 13 [5,1,8,0,4,7,10,3,0,2] [12] [] t202793 = true := by
  decide +kernel
def t176565 : CertTree := (.branch false t202804 [(2,t202805),(3,t202806),(6,t202807)])
theorem t176565_ok : checkTreeNode 11 72 12 [6,1,0,0,4,5,0,3,8,2] [] [] t176565 = true := by
  dsimp only [t176565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202804_ok,t202805_ok,t202806_ok,t202807_ok]
  decide +kernel
def t176564 : CertTree := (.branch false t202800 [(2,t202801),(5,t202802),(6,t202803)])
theorem t176564_ok : checkTreeNode 11 72 12 [6,1,0,5,4,0,0,3,8,2] [] [] t176564 = true := by
  dsimp only [t176564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202800_ok,t202801_ok,t202802_ok,t202803_ok]
  decide +kernel
def t176563 : CertTree := (.advance 8 10 t202799)
theorem t176563_ok : checkTreeNode 11 72 12 [6,1,0,5,4,0,8,3,10,2] [] [] t176563 = true := by
  dsimp only [t176563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202799_ok]
  decide +kernel
def t176562 : CertTree := (.conflictDup 0 3 7 9)
theorem t176562_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,7,3,11,2] [] [] t176562 = true := by
  decide +kernel
def t176561 : CertTree := (.branch false t202796 [(3,t202797),(8,t202798)])
theorem t176561_ok : checkTreeNode 11 72 12 [5,1,8,0,4,11,7,3,0,2] [] [] t176561 = true := by
  dsimp only [t176561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202796_ok,t202797_ok,t202798_ok]
  decide +kernel
def t176560 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t176560_ok : checkTreeNode 11 72 12 [5,1,8,11,4,0,7,3,0,2] [] [] t176560 = true := by
  decide +kernel
def t176559 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176559_ok : checkTreeNode 11 72 12 [5,1,8,0,4,0,7,3,0,2] [11] [] t176559 = true := by
  decide +kernel
def t176558 : CertTree := (.branch false t202793 [(3,t202794),(8,t202795)])
theorem t176558_ok : checkTreeNode 11 72 12 [5,1,8,0,4,7,10,3,0,2] [] [] t176558 = true := by
  dsimp only [t176558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202793_ok,t202794_ok,t202795_ok]
  decide +kernel
def t176557 : CertTree := (.conflictDup 0 3 8 10)
theorem t176557_ok : checkTreeNode 11 72 12 [5,1,7,0,4,10,9,3,11,2] [] [] t176557 = true := by
  decide +kernel
def t176556 : CertTree := (.conflictDup 2 5 5 8)
theorem t176556_ok : checkTreeNode 11 72 12 [5,1,7,11,4,10,9,3,0,2] [] [] t176556 = true := by
  decide +kernel
def t176555 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t176555_ok : checkTreeNode 11 72 12 [5,1,7,0,4,10,9,3,0,2] [11] [] t176555 = true := by
  decide +kernel
def t142170 : CertTree := (.conflictDup 3 5 7 9)
theorem t142170_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,5,3,10,2] [] [] t142170 = true := by
  decide +kernel
def t142169 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t142169_ok : checkTreeNode 11 72 11 [6,1,0,9,4,10,5,3,0,2] [] [] t142169 = true := by
  decide +kernel
def t142168 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t142168_ok : checkTreeNode 11 72 11 [6,1,10,9,4,0,5,3,0,2] [] [] t142168 = true := by
  decide +kernel
def t142167 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142167_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,5,3,0,2] [10] [] t142167 = true := by
  decide +kernel
def t142166 : CertTree := (.advance 7 9 t176565)
theorem t142166_ok : checkTreeNode 11 72 11 [6,1,0,0,4,5,0,3,8,2] [] [] t142166 = true := by
  dsimp only [t142166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176565_ok]
  decide +kernel
def t142165 : CertTree := (.conflictDup 3 5 8 10)
theorem t142165_ok : checkTreeNode 11 72 11 [6,1,0,8,4,5,0,3,10,2] [] [] t142165 = true := by
  decide +kernel
def t142164 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142164_ok : checkTreeNode 11 72 11 [6,1,0,8,4,5,10,3,0,2] [] [] t142164 = true := by
  decide +kernel
def t142163 : CertTree := (.conflictDup 0 3 3 6)
theorem t142163_ok : checkTreeNode 11 72 11 [6,1,10,8,4,5,0,3,0,2] [] [] t142163 = true := by
  decide +kernel
def t142162 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t142162_ok : checkTreeNode 11 72 11 [6,1,0,8,4,5,0,3,0,2] [10] [] t142162 = true := by
  decide +kernel
def t142161 : CertTree := (.advance 7 9 t176564)
theorem t142161_ok : checkTreeNode 11 72 11 [6,1,0,5,4,0,0,3,8,2] [] [] t142161 = true := by
  dsimp only [t142161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176564_ok]
  decide +kernel
def t142160 : CertTree := (.advance 6 8 t176563)
theorem t142160_ok : checkTreeNode 11 72 11 [6,1,0,5,4,0,8,3,10,2] [] [] t142160 = true := by
  dsimp only [t142160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176563_ok]
  decide +kernel
def t142159 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t142159_ok : checkTreeNode 11 72 11 [6,1,0,5,4,10,8,3,0,2] [] [] t142159 = true := by
  decide +kernel
def t142158 : CertTree := (.conflictDup 1 3 6 8)
theorem t142158_ok : checkTreeNode 11 72 11 [6,1,10,5,4,0,8,3,0,2] [] [] t142158 = true := by
  decide +kernel
def t142157 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142157_ok : checkTreeNode 11 72 11 [6,1,0,5,4,0,8,3,0,2] [10] [] t142157 = true := by
  decide +kernel
def t142156 : CertTree := (.conflictDup 4 6 8 10)
theorem t142156_ok : checkTreeNode 11 72 11 [6,1,0,5,4,8,0,3,10,2] [] [] t142156 = true := by
  decide +kernel
def t142155 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t142155_ok : checkTreeNode 11 72 11 [6,1,0,5,4,8,10,3,0,2] [] [] t142155 = true := by
  decide +kernel
def t142154 : CertTree := (.conflictDup 0 3 3 6)
theorem t142154_ok : checkTreeNode 11 72 11 [6,1,10,5,4,8,0,3,0,2] [] [] t142154 = true := by
  decide +kernel
def t142153 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t142153_ok : checkTreeNode 11 72 11 [6,1,0,5,4,8,0,3,0,2] [10] [] t142153 = true := by
  decide +kernel
def t142152 : CertTree := (.dual 4 [(1,p 0x41ce2c420c2104),(2,p 0x39ce)] [])
theorem t142152_ok : checkTreeNode 11 72 11 [8,1,5,0,4,7,0,3,10,2] [] [] t142152 = true := by
  decide +kernel
def t142151 : CertTree := (.dual 4 [(1,p 0x2a52502c420c2104)] [])
theorem t142151_ok : checkTreeNode 11 72 11 [8,1,5,0,4,7,10,3,0,2] [] [] t142151 = true := by
  decide +kernel
def t142150 : CertTree := (.conflictDup 0 3 3 5)
theorem t142150_ok : checkTreeNode 11 72 11 [8,1,5,10,4,7,0,3,0,2] [] [] t142150 = true := by
  decide +kernel
def t142149 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142149_ok : checkTreeNode 11 72 11 [8,1,5,0,4,7,0,3,0,2] [10] [] t142149 = true := by
  decide +kernel
def t142148 : CertTree := (.branch false t176559 [(3,t176560),(5,t176561),(8,t176562)])
theorem t142148_ok : checkTreeNode 11 72 11 [5,1,8,0,4,0,7,3,0,2] [] [] t142148 = true := by
  dsimp only [t142148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176559_ok,t176560_ok,t176561_ok,t176562_ok]
  decide +kernel
def t142147 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t142147_ok : checkTreeNode 11 72 11 [5,1,8,0,4,7,0,3,10,2] [] [] t142147 = true := by
  decide +kernel
def t142146 : CertTree := (.advance 4 6 t176558)
theorem t142146_ok : checkTreeNode 11 72 11 [5,1,8,0,4,7,10,3,0,2] [] [] t142146 = true := by
  dsimp only [t142146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176558_ok]
  decide +kernel
def t142145 : CertTree := (.conflictDup 0 3 3 5)
theorem t142145_ok : checkTreeNode 11 72 11 [5,1,8,10,4,7,0,3,0,2] [] [] t142145 = true := by
  decide +kernel
def t142144 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142144_ok : checkTreeNode 11 72 11 [5,1,8,0,4,7,0,3,0,2] [10] [] t142144 = true := by
  decide +kernel
def t142143 : CertTree := (.conflictDup 6 8 8 10)
theorem t142143_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,9,3,10,2] [] [] t142143 = true := by
  decide +kernel
def t142142 : CertTree := (.branch false t176555 [(3,t176556),(8,t176557)])
theorem t142142_ok : checkTreeNode 11 72 11 [5,1,7,0,4,10,9,3,0,2] [] [] t142142 = true := by
  dsimp only [t142142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176555_ok,t176556_ok,t176557_ok]
  decide +kernel
def t142141 : CertTree := (.dual 4 [(1,p 0x15292822318a)] [])
theorem t142141_ok : checkTreeNode 11 72 11 [5,1,7,10,4,0,9,3,0,2] [] [] t142141 = true := by
  decide +kernel
def t142140 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t142140_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,9,3,0,2] [10] [] t142140 = true := by
  decide +kernel
def t102743 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t102743_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,5,3,9,2] [] [] t102743 = true := by
  decide +kernel
def t102742 : CertTree := (.dual 10001 [(455,p 0x15292814938f2c418820c2),(454,p 0x15292814938d2c418820c2),(455,p 0x15292814938d24418818c2),(454,p 0xa94940b1c318818c2)] [])
theorem t102742_ok : checkTreeNode 11 72 10 [6,1,0,0,4,9,5,3,0,2] [] [] t102742 = true := by
  decide +kernel
def t102741 : CertTree := (.branch false t142167 [(2,t142168),(5,t142169),(8,t142170)])
theorem t102741_ok : checkTreeNode 11 72 10 [6,1,0,9,4,0,5,3,0,2] [] [] t102741 = true := by
  dsimp only [t102741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142167_ok,t142168_ok,t142169_ok,t142170_ok]
  decide +kernel
def t102740 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e44831458a41852082102),(556,p 0x2a5250292722418a2c420c2104)] [])
theorem t102740_ok : checkTreeNode 11 72 10 [6,1,9,0,4,0,5,3,0,2] [] [] t102740 = true := by
  decide +kernel
def t102739 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t102739_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,5,3,0,2] [9] [] t102739 = true := by
  decide +kernel
def t102738 : CertTree := (.advance 8 10 t142166)
theorem t102738_ok : checkTreeNode 11 72 10 [6,1,0,0,4,5,0,3,8,2] [] [] t102738 = true := by
  dsimp only [t102738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142166_ok]
  decide +kernel
def t102737 : CertTree := (.branch false t142162 [(2,t142163),(6,t142164),(8,t142165)])
theorem t102737_ok : checkTreeNode 11 72 10 [6,1,0,8,4,5,0,3,0,2] [] [] t102737 = true := by
  dsimp only [t102737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142162_ok,t142163_ok,t142164_ok,t142165_ok]
  decide +kernel
def t102736 : CertTree := (.advance 8 10 t142161)
theorem t102736_ok : checkTreeNode 11 72 10 [6,1,0,5,4,0,0,3,8,2] [] [] t102736 = true := by
  dsimp only [t102736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142161_ok]
  decide +kernel
def t102735 : CertTree := (.branch false t142157 [(2,t142158),(5,t142159),(8,t142160)])
theorem t102735_ok : checkTreeNode 11 72 10 [6,1,0,5,4,0,8,3,0,2] [] [] t102735 = true := by
  dsimp only [t102735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142157_ok,t142158_ok,t142159_ok,t142160_ok]
  decide +kernel
def t102734 : CertTree := (.branch false t142153 [(2,t142154),(6,t142155),(8,t142156)])
theorem t102734_ok : checkTreeNode 11 72 10 [6,1,0,5,4,8,0,3,0,2] [] [] t102734 = true := by
  dsimp only [t102734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142153_ok,t142154_ok,t142155_ok,t142156_ok]
  decide +kernel
def t102733 : CertTree := (.branch false t142149 [(3,t142150),(6,t142151),(8,t142152)])
theorem t102733_ok : checkTreeNode 11 72 10 [8,1,5,0,4,7,0,3,0,2] [] [] t102733 = true := by
  dsimp only [t102733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142149_ok,t142150_ok,t142151_ok,t142152_ok]
  decide +kernel
def t102732 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t102732_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,0,3,9,2] [] [] t102732 = true := by
  decide +kernel
def t102731 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t102731_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,9,3,0,2] [] [] t102731 = true := by
  decide +kernel
def t102730 : CertTree := (.conflictDup 0 3 4 6)
theorem t102730_ok : checkTreeNode 11 72 10 [7,1,5,0,4,9,0,3,0,2] [] [] t102730 = true := by
  decide +kernel
def t102729 : CertTree := (.conflictDup 0 3 3 5)
theorem t102729_ok : checkTreeNode 11 72 10 [7,1,5,9,4,0,0,3,0,2] [] [] t102729 = true := by
  decide +kernel
def t102728 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t102728_ok : checkTreeNode 11 72 10 [7,1,5,0,4,0,0,3,0,2] [9] [] t102728 = true := by
  decide +kernel
def t102727 : CertTree := (.conflictDup 4 6 7 9)
theorem t102727_ok : checkTreeNode 11 72 10 [5,1,0,0,4,8,7,3,9,2] [] [] t102727 = true := by
  decide +kernel
def t102726 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102726_ok : checkTreeNode 11 72 10 [5,1,0,9,4,8,7,3,0,2] [] [] t102726 = true := by
  decide +kernel
def t102725 : CertTree := (.conflictDup 1 3 6 8)
theorem t102725_ok : checkTreeNode 11 72 10 [5,1,9,0,4,8,7,3,0,2] [] [] t102725 = true := by
  decide +kernel
def t102724 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102724_ok : checkTreeNode 11 72 10 [5,1,0,0,4,8,7,3,0,2] [9] [] t102724 = true := by
  decide +kernel
def t102723 : CertTree := (.conflictDup 3 5 7 9)
theorem t102723_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,7,3,9,2] [] [] t102723 = true := by
  decide +kernel
def t102722 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102722_ok : checkTreeNode 11 72 10 [5,1,0,8,4,9,7,3,0,2] [] [] t102722 = true := by
  decide +kernel
def t102721 : CertTree := (.conflictDup 1 3 6 8)
theorem t102721_ok : checkTreeNode 11 72 10 [5,1,9,8,4,0,7,3,0,2] [] [] t102721 = true := by
  decide +kernel
def t102720 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102720_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,7,3,0,2] [9] [] t102720 = true := by
  decide +kernel
def t102719 : CertTree := (.advance 6 8 t142148)
theorem t102719_ok : checkTreeNode 11 72 10 [5,1,8,0,4,0,7,3,0,2] [] [] t102719 = true := by
  dsimp only [t102719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142148_ok]
  decide +kernel
def t102718 : CertTree := (.conflictDup 4 6 8 10)
theorem t102718_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,0,3,9,2] [] [] t102718 = true := by
  decide +kernel
def t102717 : CertTree := (.conflictDup 3 5 6 8)
theorem t102717_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,9,3,0,2] [] [] t102717 = true := by
  decide +kernel
def t102716 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t102716_ok : checkTreeNode 11 72 10 [5,1,9,8,4,7,0,3,0,2] [] [] t102716 = true := by
  decide +kernel
def t102715 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102715_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,0,3,0,2] [9] [] t102715 = true := by
  decide +kernel
def t102714 : CertTree := (.branch false t142144 [(3,t142145),(6,t142146),(8,t142147)])
theorem t102714_ok : checkTreeNode 11 72 10 [5,1,8,0,4,7,0,3,0,2] [] [] t102714 = true := by
  dsimp only [t102714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142144_ok,t142145_ok,t142146_ok,t142147_ok]
  decide +kernel
def t102713 : CertTree := (.conflictDup 3 5 8 10)
theorem t102713_ok : checkTreeNode 11 72 10 [5,1,0,7,4,8,0,3,9,2] [] [] t102713 = true := by
  decide +kernel
def t102712 : CertTree := (.conflictDup 4 6 6 8)
theorem t102712_ok : checkTreeNode 11 72 10 [5,1,0,7,4,8,9,3,0,2] [] [] t102712 = true := by
  decide +kernel
def t102711 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t102711_ok : checkTreeNode 11 72 10 [5,1,9,7,4,8,0,3,0,2] [] [] t102711 = true := by
  decide +kernel
def t102710 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102710_ok : checkTreeNode 11 72 10 [5,1,0,7,4,8,0,3,0,2] [9] [] t102710 = true := by
  decide +kernel
def t102709 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t102709_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,0,3,9,2] [] [] t102709 = true := by
  decide +kernel
def t102708 : CertTree := (.branch false t142140 [(3,t142141),(5,t142142),(8,t142143)])
theorem t102708_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,9,3,0,2] [] [] t102708 = true := by
  dsimp only [t102708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142140_ok,t142141_ok,t142142_ok,t142143_ok]
  decide +kernel
def t102707 : CertTree := (.conflictDup 0 3 4 6)
theorem t102707_ok : checkTreeNode 11 72 10 [5,1,7,0,4,9,0,3,0,2] [] [] t102707 = true := by
  decide +kernel
def t102706 : CertTree := (.conflictDup 0 3 3 5)
theorem t102706_ok : checkTreeNode 11 72 10 [5,1,7,9,4,0,0,3,0,2] [] [] t102706 = true := by
  decide +kernel
def t102705 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t102705_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,0,3,0,2] [9] [] t102705 = true := by
  decide +kernel
def t63559 : CertTree := (.branch false t102739 [(2,t102740),(3,t102741),(5,t102742),(8,t102743)])
theorem t63559_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,5,3,0,2] [] [] t63559 = true := by
  dsimp only [t63559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102739_ok,t102740_ok,t102741_ok,t102742_ok,t102743_ok]
  decide +kernel
def t63558 : CertTree := (.dual 5000 [(294,p 0x1528e610728f18830a410b),(1765,p 0x1ce7084205)] [])
theorem t63558_ok : checkTreeNode 11 72 9 [0,1,6,0,4,5,0,3,8,2] [] [] t63558 = true := by
  decide +kernel
def t63557 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f18830a410b),(2,p 0x15292814938d1483084109),(2,p 0x1529280a4207),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t63557_ok : checkTreeNode 11 72 9 [0,1,6,0,4,5,8,3,0,2] [] [] t63557 = true := by
  decide +kernel
def t63556 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t63556_ok : checkTreeNode 11 72 9 [0,1,6,8,4,5,0,3,0,2] [] [] t63556 = true := by
  decide +kernel
def t63555 : CertTree := (.conflictDup 0 2 4 6)
theorem t63555_ok : checkTreeNode 11 72 9 [8,1,6,0,4,5,0,3,0,2] [] [] t63555 = true := by
  decide +kernel
def t63554 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t63554_ok : checkTreeNode 11 72 9 [0,1,6,0,4,5,0,3,0,2] [8] [] t63554 = true := by
  decide +kernel
def t63553 : CertTree := (.advance 4 6 t102738)
theorem t63553_ok : checkTreeNode 11 72 9 [6,1,0,0,4,5,0,3,8,2] [] [] t63553 = true := by
  dsimp only [t63553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102738_ok]
  decide +kernel
def t63552 : CertTree := (.dual 8 [(1,p 0xa94940d24418818c2),(1,p 0xa94940d1c318818c2)] [])
theorem t63552_ok : checkTreeNode 11 72 9 [6,1,0,0,4,5,8,3,0,2] [] [] t63552 = true := by
  decide +kernel
def t63551 : CertTree := (.advance 4 6 t102737)
theorem t63551_ok : checkTreeNode 11 72 9 [6,1,0,8,4,5,0,3,0,2] [] [] t63551 = true := by
  dsimp only [t63551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102737_ok]
  decide +kernel
def t63550 : CertTree := (.conflictDup 1 3 4 6)
theorem t63550_ok : checkTreeNode 11 72 9 [6,1,8,0,4,5,0,3,0,2] [] [] t63550 = true := by
  decide +kernel
def t63549 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63549_ok : checkTreeNode 11 72 9 [6,1,0,0,4,5,0,3,0,2] [8] [] t63549 = true := by
  decide +kernel
def t63548 : CertTree := (.advance 3 5 t102736)
theorem t63548_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,0,3,8,2] [] [] t63548 = true := by
  dsimp only [t63548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102736_ok]
  decide +kernel
def t63547 : CertTree := (.advance 3 5 t102735)
theorem t63547_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,8,3,0,2] [] [] t63547 = true := by
  dsimp only [t63547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102735_ok]
  decide +kernel
def t63546 : CertTree := (.advance 3 5 t102734)
theorem t63546_ok : checkTreeNode 11 72 9 [6,1,0,5,4,8,0,3,0,2] [] [] t63546 = true := by
  dsimp only [t63546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102734_ok]
  decide +kernel
def t63545 : CertTree := (.conflictDup 1 3 3 5)
theorem t63545_ok : checkTreeNode 11 72 9 [6,1,8,5,4,0,0,3,0,2] [] [] t63545 = true := by
  decide +kernel
def t63544 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t63544_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,0,3,0,2] [8] [] t63544 = true := by
  decide +kernel
def t63543 : CertTree := (.conflictDup 4 6 7 9)
theorem t63543_ok : checkTreeNode 11 72 9 [0,1,5,0,4,7,0,3,8,2] [] [] t63543 = true := by
  decide +kernel
def t63542 : CertTree := (.conflictDup 4 6 6 8)
theorem t63542_ok : checkTreeNode 11 72 9 [0,1,5,0,4,7,8,3,0,2] [] [] t63542 = true := by
  decide +kernel
def t63541 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t63541_ok : checkTreeNode 11 72 9 [0,1,5,8,4,7,0,3,0,2] [] [] t63541 = true := by
  decide +kernel
def t63540 : CertTree := (.advance 0 2 t102733)
theorem t63540_ok : checkTreeNode 11 72 9 [8,1,5,0,4,7,0,3,0,2] [] [] t63540 = true := by
  dsimp only [t63540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102733_ok]
  decide +kernel
def t63539 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t63539_ok : checkTreeNode 11 72 9 [0,1,5,0,4,7,0,3,0,2] [8] [] t63539 = true := by
  decide +kernel
def t63538 : CertTree := (.branch false t102728 [(3,t102729),(5,t102730),(6,t102731),(8,t102732)])
theorem t63538_ok : checkTreeNode 11 72 9 [7,1,5,0,4,0,0,3,0,2] [] [] t63538 = true := by
  dsimp only [t63538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102728_ok,t102729_ok,t102730_ok,t102731_ok,t102732_ok]
  decide +kernel
def t63537 : CertTree := (.conflictDup 6 8 8 10)
theorem t63537_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,7,3,8,2] [] [] t63537 = true := by
  decide +kernel
def t63536 : CertTree := (.branch false t102724 [(2,t102725),(3,t102726),(8,t102727)])
theorem t63536_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,7,3,0,2] [] [] t63536 = true := by
  dsimp only [t63536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102724_ok,t102725_ok,t102726_ok,t102727_ok]
  decide +kernel
def t63535 : CertTree := (.branch false t102720 [(2,t102721),(5,t102722),(8,t102723)])
theorem t63535_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,7,3,0,2] [] [] t63535 = true := by
  dsimp only [t63535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102720_ok,t102721_ok,t102722_ok,t102723_ok]
  decide +kernel
def t63534 : CertTree := (.advance 1 3 t102719)
theorem t63534_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,7,3,0,2] [] [] t63534 = true := by
  dsimp only [t63534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102719_ok]
  decide +kernel
def t63533 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t63533_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,7,3,0,2] [8] [] t63533 = true := by
  decide +kernel
def t63532 : CertTree := (.conflictDup 4 6 7 9)
theorem t63532_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,0,3,8,2] [] [] t63532 = true := by
  decide +kernel
def t63531 : CertTree := (.conflictDup 4 6 6 8)
theorem t63531_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,8,3,0,2] [] [] t63531 = true := by
  decide +kernel
def t63530 : CertTree := (.branch false t102715 [(2,t102716),(6,t102717),(8,t102718)])
theorem t63530_ok : checkTreeNode 11 72 9 [5,1,0,8,4,7,0,3,0,2] [] [] t63530 = true := by
  dsimp only [t63530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102715_ok,t102716_ok,t102717_ok,t102718_ok]
  decide +kernel
def t63529 : CertTree := (.advance 1 3 t102714)
theorem t63529_ok : checkTreeNode 11 72 9 [5,1,8,0,4,7,0,3,0,2] [] [] t63529 = true := by
  dsimp only [t63529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102714_ok]
  decide +kernel
def t63528 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63528_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,0,3,0,2] [8] [] t63528 = true := by
  decide +kernel
def t63527 : CertTree := (.conflictDup 3 5 7 9)
theorem t63527_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,0,3,8,2] [] [] t63527 = true := by
  decide +kernel
def t63526 : CertTree := (.conflictDup 3 5 6 8)
theorem t63526_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,8,3,0,2] [] [] t63526 = true := by
  decide +kernel
def t63525 : CertTree := (.branch false t102710 [(2,t102711),(6,t102712),(8,t102713)])
theorem t63525_ok : checkTreeNode 11 72 9 [5,1,0,7,4,8,0,3,0,2] [] [] t63525 = true := by
  dsimp only [t63525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102710_ok,t102711_ok,t102712_ok,t102713_ok]
  decide +kernel
def t63524 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t63524_ok : checkTreeNode 11 72 9 [5,1,8,7,4,0,0,3,0,2] [] [] t63524 = true := by
  decide +kernel
def t63523 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t63523_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,0,3,0,2] [8] [] t63523 = true := by
  decide +kernel
def t63522 : CertTree := (.branch false t102705 [(3,t102706),(5,t102707),(6,t102708),(8,t102709)])
theorem t63522_ok : checkTreeNode 11 72 9 [5,1,7,0,4,0,0,3,0,2] [] [] t63522 = true := by
  dsimp only [t63522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102705_ok,t102706_ok,t102707_ok,t102708_ok,t102709_ok]
  decide +kernel
def t32420 : CertTree := (.advance 6 8 t63559)
theorem t32420_ok : checkTreeNode 11 72 8 [6,1,0,0,4,0,5,3,0,2] [] [] t32420 = true := by
  dsimp only [t32420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63559_ok]
  decide +kernel
def t32419 : CertTree := (.branch false t63554 [(0,t63555),(3,t63556),(6,t63557),(8,t63558)])
theorem t32419_ok : checkTreeNode 11 72 8 [0,1,6,0,4,5,0,3,0,2] [] [] t32419 = true := by
  dsimp only [t32419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63554_ok,t63555_ok,t63556_ok,t63557_ok,t63558_ok]
  decide +kernel
def t32418 : CertTree := (.branch false t63549 [(2,t63550),(3,t63551),(6,t63552),(8,t63553)])
theorem t32418_ok : checkTreeNode 11 72 8 [6,1,0,0,4,5,0,3,0,2] [] [] t32418 = true := by
  dsimp only [t32418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63549_ok,t63550_ok,t63551_ok,t63552_ok,t63553_ok]
  decide +kernel
def t32417 : CertTree := (.branch false t63544 [(2,t63545),(5,t63546),(6,t63547),(8,t63548)])
theorem t32417_ok : checkTreeNode 11 72 8 [6,1,0,5,4,0,0,3,0,2] [] [] t32417 = true := by
  dsimp only [t32417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63544_ok,t63545_ok,t63546_ok,t63547_ok,t63548_ok]
  decide +kernel
def t32416 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t32416_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,0,3,7,2] [] [] t32416 = true := by
  decide +kernel
def t32415 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t32415_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,7,3,0,2] [] [] t32415 = true := by
  decide +kernel
def t32414 : CertTree := (.branch false t63539 [(0,t63540),(3,t63541),(6,t63542),(8,t63543)])
theorem t32414_ok : checkTreeNode 11 72 8 [0,1,5,0,4,7,0,3,0,2] [] [] t32414 = true := by
  dsimp only [t32414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63539_ok,t63540_ok,t63541_ok,t63542_ok,t63543_ok]
  decide +kernel
def t32413 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t32413_ok : checkTreeNode 11 72 8 [0,1,5,7,4,0,0,3,0,2] [] [] t32413 = true := by
  decide +kernel
def t32412 : CertTree := (.advance 0 2 t63538)
theorem t32412_ok : checkTreeNode 11 72 8 [7,1,5,0,4,0,0,3,0,2] [] [] t32412 = true := by
  dsimp only [t32412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63538_ok]
  decide +kernel
def t32411 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t32411_ok : checkTreeNode 11 72 8 [0,1,5,0,4,0,0,3,0,2] [7] [] t32411 = true := by
  decide +kernel
def t32410 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t32410_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,0,3,7,2] [] [] t32410 = true := by
  decide +kernel
def t32409 : CertTree := (.branch false t63533 [(2,t63534),(3,t63535),(5,t63536),(8,t63537)])
theorem t32409_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,7,3,0,2] [] [] t32409 = true := by
  dsimp only [t32409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63533_ok,t63534_ok,t63535_ok,t63536_ok,t63537_ok]
  decide +kernel
def t32408 : CertTree := (.branch false t63528 [(2,t63529),(3,t63530),(6,t63531),(8,t63532)])
theorem t32408_ok : checkTreeNode 11 72 8 [5,1,0,0,4,7,0,3,0,2] [] [] t32408 = true := by
  dsimp only [t32408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63528_ok,t63529_ok,t63530_ok,t63531_ok,t63532_ok]
  decide +kernel
def t32407 : CertTree := (.branch false t63523 [(2,t63524),(5,t63525),(6,t63526),(8,t63527)])
theorem t32407_ok : checkTreeNode 11 72 8 [5,1,0,7,4,0,0,3,0,2] [] [] t32407 = true := by
  dsimp only [t32407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63523_ok,t63524_ok,t63525_ok,t63526_ok,t63527_ok]
  decide +kernel
def t32406 : CertTree := (.advance 1 3 t63522)
theorem t32406_ok : checkTreeNode 11 72 8 [5,1,7,0,4,0,0,3,0,2] [] [] t32406 = true := by
  dsimp only [t32406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63522_ok]
  decide +kernel
def t32405 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t32405_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,0,3,0,2] [7] [] t32405 = true := by
  decide +kernel
def t13750 : CertTree := (.conflictDup 6 8 8 10)
theorem t13750_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,5,3,6,2] [] [] t13750 = true := by
  decide +kernel
def t13749 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13749_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,5,3,0,2] [] [] t13749 = true := by
  decide +kernel
def t13748 : CertTree := (.dual 10000 [(1250,p 0xa94940a49c890628731058a3109),(833,p 0xa929405)] [])
theorem t13748_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,5,3,0,2] [] [] t13748 = true := by
  decide +kernel
def t13747 : CertTree := (.dual 7 [(1,p 0xa94940a49c990628b14830a4109)] [])
theorem t13747_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,5,3,0,2] [] [] t13747 = true := by
  decide +kernel
def t13746 : CertTree := (.advance 0 2 t32420)
theorem t13746_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,5,3,0,2] [] [] t13746 = true := by
  dsimp only [t13746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32420_ok]
  decide +kernel
def t13745 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t13745_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,5,3,0,2] [6] [] t13745 = true := by
  decide +kernel
def t13744 : CertTree := (.conflictDup 4 6 7 9)
theorem t13744_ok : checkTreeNode 11 72 7 [0,1,0,0,4,5,0,3,6,2] [] [] t13744 = true := by
  decide +kernel
def t13743 : CertTree := (.conflictDup 4 6 6 8)
theorem t13743_ok : checkTreeNode 11 72 7 [0,1,0,0,4,5,6,3,0,2] [] [] t13743 = true := by
  decide +kernel
def t13742 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13742_ok : checkTreeNode 11 72 7 [0,1,0,6,4,5,0,3,0,2] [] [] t13742 = true := by
  decide +kernel
def t13741 : CertTree := (.advance 1 3 t32419)
theorem t13741_ok : checkTreeNode 11 72 7 [0,1,6,0,4,5,0,3,0,2] [] [] t13741 = true := by
  dsimp only [t13741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32419_ok]
  decide +kernel
def t13740 : CertTree := (.advance 0 2 t32418)
theorem t13740_ok : checkTreeNode 11 72 7 [6,1,0,0,4,5,0,3,0,2] [] [] t13740 = true := by
  dsimp only [t13740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32418_ok]
  decide +kernel
def t13739 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13739_ok : checkTreeNode 11 72 7 [0,1,0,0,4,5,0,3,0,2] [6] [] t13739 = true := by
  decide +kernel
def t13738 : CertTree := (.conflictDup 3 5 7 9)
theorem t13738_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,0,3,6,2] [] [] t13738 = true := by
  decide +kernel
def t13737 : CertTree := (.conflictDup 3 5 6 8)
theorem t13737_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,6,3,0,2] [] [] t13737 = true := by
  decide +kernel
def t13736 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13736_ok : checkTreeNode 11 72 7 [0,1,0,5,4,6,0,3,0,2] [] [] t13736 = true := by
  decide +kernel
def t13735 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13735_ok : checkTreeNode 11 72 7 [0,1,6,5,4,0,0,3,0,2] [] [] t13735 = true := by
  decide +kernel
def t13734 : CertTree := (.advance 0 2 t32417)
theorem t13734_ok : checkTreeNode 11 72 7 [6,1,0,5,4,0,0,3,0,2] [] [] t13734 = true := by
  dsimp only [t13734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32417_ok]
  decide +kernel
def t13733 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13733_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,0,3,0,2] [6] [] t13733 = true := by
  decide +kernel
def t13732 : CertTree := (.branch false t32411 [(0,t32412),(3,t32413),(5,t32414),(6,t32415),(8,t32416)])
theorem t13732_ok : checkTreeNode 11 72 7 [0,1,5,0,4,0,0,3,0,2] [] [] t13732 = true := by
  dsimp only [t13732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32411_ok,t32412_ok,t32413_ok,t32414_ok,t32415_ok,t32416_ok]
  decide +kernel
def t13731 : CertTree := (.branch false t32405 [(2,t32406),(3,t32407),(5,t32408),(6,t32409),(8,t32410)])
theorem t13731_ok : checkTreeNode 11 72 7 [5,1,0,0,4,0,0,3,0,2] [] [] t13731 = true := by
  dsimp only [t13731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32405_ok,t32406_ok,t32407_ok,t32408_ok,t32409_ok,t32410_ok]
  decide +kernel
def t4494 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4494_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,0,3,5,2] [] [] t4494 = true := by
  decide +kernel
def t4493 : CertTree := (.branch false t13745 [(0,t13746),(2,t13747),(3,t13748),(5,t13749),(8,t13750)])
theorem t4493_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,5,3,0,2] [] [] t4493 = true := by
  dsimp only [t4493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13745_ok,t13746_ok,t13747_ok,t13748_ok,t13749_ok,t13750_ok]
  decide +kernel
def t4492 : CertTree := (.branch false t13739 [(0,t13740),(2,t13741),(3,t13742),(6,t13743),(8,t13744)])
theorem t4492_ok : checkTreeNode 11 72 6 [0,1,0,0,4,5,0,3,0,2] [] [] t4492 = true := by
  dsimp only [t4492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13739_ok,t13740_ok,t13741_ok,t13742_ok,t13743_ok,t13744_ok]
  decide +kernel
def t4491 : CertTree := (.branch false t13733 [(0,t13734),(2,t13735),(5,t13736),(6,t13737),(8,t13738)])
theorem t4491_ok : checkTreeNode 11 72 6 [0,1,0,5,4,0,0,3,0,2] [] [] t4491 = true := by
  dsimp only [t4491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13733_ok,t13734_ok,t13735_ok,t13736_ok,t13737_ok,t13738_ok]
  decide +kernel
def t4490 : CertTree := (.advance 1 3 t13732)
theorem t4490_ok : checkTreeNode 11 72 6 [0,1,5,0,4,0,0,3,0,2] [] [] t4490 = true := by
  dsimp only [t4490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13732_ok]
  decide +kernel
def t4489 : CertTree := (.advance 0 2 t13731)
theorem t4489_ok : checkTreeNode 11 72 6 [5,1,0,0,4,0,0,3,0,2] [] [] t4489 = true := by
  dsimp only [t4489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13731_ok]
  decide +kernel
def t4488 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t4488_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,0,3,0,2] [5] [] t4488 = true := by
  decide +kernel
def t1124 : CertTree := (.branch false t4488 [(0,t4489),(2,t4490),(3,t4491),(5,t4492),(6,t4493),(8,t4494)])
theorem t1124_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,0,3,0,2] [] [] t1124 = true := by
  dsimp only [t1124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4488_ok,t4489_ok,t4490_ok,t4491_ok,t4492_ok,t4493_ok,t4494_ok]
  decide +kernel
end Pure11L72
