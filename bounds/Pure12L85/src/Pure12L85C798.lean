import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210990 : CertTree := (.conflictDup 3 6 8 11)
theorem t210990_ok : checkTreeNode 12 85 18 [1,3,11,13,5,7,9,10,17,6,2] [] [] t210990 = true := by
  decide +kernel
def t210989 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210989_ok : checkTreeNode 12 85 18 [1,3,11,13,5,7,9,10,0,6,2] [17] [] t210989 = true := by
  decide +kernel
def t210455 : CertTree := (.conflictDup 2 4 8 11)
theorem t210455_ok : checkTreeNode 12 85 17 [1,3,11,13,5,7,10,9,16,6,2] [] [] t210455 = true := by
  decide +kernel
def t210454 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210454_ok : checkTreeNode 12 85 17 [1,3,11,13,5,7,10,9,0,6,2] [16] [] t210454 = true := by
  decide +kernel
def t210453 : CertTree := (.branch false t210989 [(8,t210990)])
theorem t210453_ok : checkTreeNode 12 85 17 [1,3,11,13,5,7,9,10,0,6,2] [] [] t210453 = true := by
  dsimp only [t210453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210989_ok,t210990_ok]
  decide +kernel
def t208959 : CertTree := (.conflictDup 3 5 8 10)
theorem t208959_ok : checkTreeNode 12 85 16 [1,3,9,15,5,11,7,10,14,6,2] [] [] t208959 = true := by
  decide +kernel
def t208958 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208958_ok : checkTreeNode 12 85 16 [1,3,9,0,5,11,7,10,14,6,2] [15] [] t208958 = true := by
  decide +kernel
def t208957 : CertTree := (.conflictDup 1 4 8 11)
theorem t208957_ok : checkTreeNode 12 85 16 [1,3,9,11,5,14,7,10,15,6,2] [] [] t208957 = true := by
  decide +kernel
def t208956 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208956_ok : checkTreeNode 12 85 16 [1,3,9,11,5,14,7,10,0,6,2] [15] [] t208956 = true := by
  decide +kernel
def t208955 : CertTree := (.branch false t210454 [(8,t210455)])
theorem t208955_ok : checkTreeNode 12 85 16 [1,3,11,13,5,7,10,9,0,6,2] [] [] t208955 = true := by
  dsimp only [t208955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210454_ok,t210455_ok]
  decide +kernel
def t208954 : CertTree := (.advance 5 7 t210453)
theorem t208954_ok : checkTreeNode 12 85 16 [1,3,11,13,5,7,9,10,0,6,2] [] [] t208954 = true := by
  dsimp only [t208954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210453_ok]
  decide +kernel
def t204196 : CertTree := (.conflictDup 5 7 7 9)
theorem t204196_ok : checkTreeNode 12 85 15 [1,3,9,0,5,11,10,7,14,6,2] [] [] t204196 = true := by
  decide +kernel
def t204195 : CertTree := (.conflictDup 2 5 5 8)
theorem t204195_ok : checkTreeNode 12 85 15 [1,3,9,14,5,11,10,7,0,6,2] [] [] t204195 = true := by
  decide +kernel
def t204194 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204194_ok : checkTreeNode 12 85 15 [1,3,9,0,5,11,10,7,0,6,2] [14] [] t204194 = true := by
  decide +kernel
def t204193 : CertTree := (.conflictDup 2 4 8 10)
theorem t204193_ok : checkTreeNode 12 85 15 [1,3,9,11,5,0,10,7,14,6,2] [] [] t204193 = true := by
  decide +kernel
def t204192 : CertTree := (.conflictDup 0 4 5 7)
theorem t204192_ok : checkTreeNode 12 85 15 [1,3,9,11,5,14,10,7,0,6,2] [] [] t204192 = true := by
  decide +kernel
def t204191 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204191_ok : checkTreeNode 12 85 15 [1,3,9,11,5,0,10,7,0,6,2] [14] [] t204191 = true := by
  decide +kernel
def t204190 : CertTree := (.conflictDup 5 7 7 10)
theorem t204190_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,14,7,11,6,2] [] [] t204190 = true := by
  decide +kernel
def t204189 : CertTree := (.conflictDup 3 5 8 11)
theorem t204189_ok : checkTreeNode 12 85 15 [1,3,9,14,5,10,0,7,11,6,2] [] [] t204189 = true := by
  decide +kernel
def t204188 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204188_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,0,7,11,6,2] [14] [] t204188 = true := by
  decide +kernel
def t204187 : CertTree := (.conflictDup 5 7 7 9)
theorem t204187_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,11,7,14,6,2] [] [] t204187 = true := by
  decide +kernel
def t204186 : CertTree := (.conflictDup 2 5 5 8)
theorem t204186_ok : checkTreeNode 12 85 15 [1,3,9,14,5,10,11,7,0,6,2] [] [] t204186 = true := by
  decide +kernel
def t204185 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204185_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,11,7,0,6,2] [14] [] t204185 = true := by
  decide +kernel
def t204184 : CertTree := (.conflictDup 1 4 8 11)
theorem t204184_ok : checkTreeNode 12 85 15 [1,3,9,10,5,0,11,7,14,6,2] [] [] t204184 = true := by
  decide +kernel
def t204183 : CertTree := (.conflictDup 2 4 4 6)
theorem t204183_ok : checkTreeNode 12 85 15 [1,3,9,10,5,14,11,7,0,6,2] [] [] t204183 = true := by
  decide +kernel
def t204182 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204182_ok : checkTreeNode 12 85 15 [1,3,9,10,5,0,11,7,0,6,2] [14] [] t204182 = true := by
  decide +kernel
def t204181 : CertTree := (.branch false t208958 [(3,t208959)])
theorem t204181_ok : checkTreeNode 12 85 15 [1,3,9,0,5,11,7,10,14,6,2] [] [] t204181 = true := by
  dsimp only [t204181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208958_ok,t208959_ok]
  decide +kernel
def t204180 : CertTree := (.conflictDup 2 5 5 8)
theorem t204180_ok : checkTreeNode 12 85 15 [1,3,9,14,5,11,7,10,0,6,2] [] [] t204180 = true := by
  decide +kernel
def t204179 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204179_ok : checkTreeNode 12 85 15 [1,3,9,0,5,11,7,10,0,6,2] [14] [] t204179 = true := by
  decide +kernel
def t204178 : CertTree := (.conflictDup 2 4 8 10)
theorem t204178_ok : checkTreeNode 12 85 15 [1,3,9,11,5,0,7,10,14,6,2] [] [] t204178 = true := by
  decide +kernel
def t204177 : CertTree := (.branch false t208956 [(8,t208957)])
theorem t204177_ok : checkTreeNode 12 85 15 [1,3,9,11,5,14,7,10,0,6,2] [] [] t204177 = true := by
  dsimp only [t204177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208956_ok,t208957_ok]
  decide +kernel
def t204176 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204176_ok : checkTreeNode 12 85 15 [1,3,9,11,5,0,7,10,0,6,2] [14] [] t204176 = true := by
  decide +kernel
def t204175 : CertTree := (.conflictDup 4 7 8 11)
theorem t204175_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,7,11,14,6,2] [] [] t204175 = true := by
  decide +kernel
def t204174 : CertTree := (.conflictDup 2 5 5 8)
theorem t204174_ok : checkTreeNode 12 85 15 [1,3,9,14,5,10,7,11,0,6,2] [] [] t204174 = true := by
  decide +kernel
def t204173 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204173_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,7,11,0,6,2] [14] [] t204173 = true := by
  decide +kernel
def t204172 : CertTree := (.conflictDup 1 4 8 11)
theorem t204172_ok : checkTreeNode 12 85 15 [1,3,9,10,5,0,7,11,14,6,2] [] [] t204172 = true := by
  decide +kernel
def t204171 : CertTree := (.conflictDup 2 4 4 6)
theorem t204171_ok : checkTreeNode 12 85 15 [1,3,9,10,5,14,7,11,0,6,2] [] [] t204171 = true := by
  decide +kernel
def t204170 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204170_ok : checkTreeNode 12 85 15 [1,3,9,10,5,0,7,11,0,6,2] [14] [] t204170 = true := by
  decide +kernel
def t204169 : CertTree := (.advance 0 3 t208955)
theorem t204169_ok : checkTreeNode 12 85 15 [1,3,11,13,5,7,10,9,0,6,2] [] [] t204169 = true := by
  dsimp only [t204169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208955_ok]
  decide +kernel
def t204168 : CertTree := (.advance 0 3 t208954)
theorem t204168_ok : checkTreeNode 12 85 15 [1,3,11,13,5,7,9,10,0,6,2] [] [] t204168 = true := by
  dsimp only [t204168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208954_ok]
  decide +kernel
def t192714 : CertTree := (.branch false t204194 [(3,t204195),(8,t204196)])
theorem t192714_ok : checkTreeNode 12 85 14 [1,3,9,0,5,11,10,7,0,6,2] [] [] t192714 = true := by
  dsimp only [t192714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204194_ok,t204195_ok,t204196_ok]
  decide +kernel
def t192713 : CertTree := (.branch false t204191 [(5,t204192),(8,t204193)])
theorem t192713_ok : checkTreeNode 12 85 14 [1,3,9,11,5,0,10,7,0,6,2] [] [] t192713 = true := by
  dsimp only [t192713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204191_ok,t204192_ok,t204193_ok]
  decide +kernel
def t192712 : CertTree := (.branch false t204188 [(3,t204189),(6,t204190)])
theorem t192712_ok : checkTreeNode 12 85 14 [1,3,9,0,5,10,0,7,11,6,2] [] [] t192712 = true := by
  dsimp only [t192712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204188_ok,t204189_ok,t204190_ok]
  decide +kernel
def t192711 : CertTree := (.branch false t204185 [(3,t204186),(8,t204187)])
theorem t192711_ok : checkTreeNode 12 85 14 [1,3,9,0,5,10,11,7,0,6,2] [] [] t192711 = true := by
  dsimp only [t192711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204185_ok,t204186_ok,t204187_ok]
  decide +kernel
def t192710 : CertTree := (.branch false t204182 [(5,t204183),(8,t204184)])
theorem t192710_ok : checkTreeNode 12 85 14 [1,3,9,10,5,0,11,7,0,6,2] [] [] t192710 = true := by
  dsimp only [t192710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204182_ok,t204183_ok,t204184_ok]
  decide +kernel
def t192709 : CertTree := (.branch false t204179 [(3,t204180),(8,t204181)])
theorem t192709_ok : checkTreeNode 12 85 14 [1,3,9,0,5,11,7,10,0,6,2] [] [] t192709 = true := by
  dsimp only [t192709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204179_ok,t204180_ok,t204181_ok]
  decide +kernel
def t192708 : CertTree := (.branch false t204176 [(5,t204177),(8,t204178)])
theorem t192708_ok : checkTreeNode 12 85 14 [1,3,9,11,5,0,7,10,0,6,2] [] [] t192708 = true := by
  dsimp only [t192708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204176_ok,t204177_ok,t204178_ok]
  decide +kernel
def t192707 : CertTree := (.branch false t204173 [(3,t204174),(8,t204175)])
theorem t192707_ok : checkTreeNode 12 85 14 [1,3,9,0,5,10,7,11,0,6,2] [] [] t192707 = true := by
  dsimp only [t192707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204173_ok,t204174_ok,t204175_ok]
  decide +kernel
def t192706 : CertTree := (.branch false t204170 [(5,t204171),(8,t204172)])
theorem t192706_ok : checkTreeNode 12 85 14 [1,3,9,10,5,0,7,11,0,6,2] [] [] t192706 = true := by
  dsimp only [t192706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204170_ok,t204171_ok,t204172_ok]
  decide +kernel
def t192705 : CertTree := (.conflictDup 3 6 7 10)
theorem t192705_ok : checkTreeNode 12 85 14 [1,3,0,13,5,7,11,10,9,6,2] [] [] t192705 = true := by
  decide +kernel
def t192704 : CertTree := (.conflictDup 0 3 8 11)
theorem t192704_ok : checkTreeNode 12 85 14 [1,3,13,0,5,7,11,10,9,6,2] [] [] t192704 = true := by
  decide +kernel
def t192703 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192703_ok : checkTreeNode 12 85 14 [1,3,0,0,5,7,11,10,9,6,2] [13] [] t192703 = true := by
  decide +kernel
def t192702 : CertTree := (.conflictDup 4 7 7 10)
theorem t192702_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,13,10,9,6,2] [] [] t192702 = true := by
  decide +kernel
def t192701 : CertTree := (.conflictDup 0 3 8 11)
theorem t192701_ok : checkTreeNode 12 85 14 [1,3,13,11,5,7,0,10,9,6,2] [] [] t192701 = true := by
  decide +kernel
def t192700 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192700_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,0,10,9,6,2] [13] [] t192700 = true := by
  decide +kernel
def t192699 : CertTree := (.conflictDup 4 7 7 10)
theorem t192699_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,13,9,10,6,2] [] [] t192699 = true := by
  decide +kernel
def t192698 : CertTree := (.conflictDup 3 5 8 11)
theorem t192698_ok : checkTreeNode 12 85 14 [1,3,11,13,5,7,0,9,10,6,2] [] [] t192698 = true := by
  decide +kernel
def t192697 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t192697_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,0,9,10,6,2] [13] [] t192697 = true := by
  decide +kernel
def t192696 : CertTree := (.conflictDup 6 8 8 10)
theorem t192696_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,10,9,13,6,2] [] [] t192696 = true := by
  decide +kernel
def t192695 : CertTree := (.conflictDup 0 3 5 7)
theorem t192695_ok : checkTreeNode 12 85 14 [1,3,13,11,5,7,10,9,0,6,2] [] [] t192695 = true := by
  decide +kernel
def t192694 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192694_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,10,9,0,6,2] [13] [] t192694 = true := by
  decide +kernel
def t192693 : CertTree := (.conflictDup 6 8 8 10)
theorem t192693_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,10,9,13,6,2] [] [] t192693 = true := by
  decide +kernel
def t192692 : CertTree := (.advance 1 3 t204169)
theorem t192692_ok : checkTreeNode 12 85 14 [1,3,11,13,5,7,10,9,0,6,2] [] [] t192692 = true := by
  dsimp only [t192692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204169_ok]
  decide +kernel
def t192691 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192691_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,10,9,0,6,2] [13] [] t192691 = true := by
  decide +kernel
def t192690 : CertTree := (.conflictDup 5 7 7 9)
theorem t192690_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,13,9,11,6,2] [] [] t192690 = true := by
  decide +kernel
def t192689 : CertTree := (.conflictDup 0 3 8 10)
theorem t192689_ok : checkTreeNode 12 85 14 [1,3,13,10,5,7,0,9,11,6,2] [] [] t192689 = true := by
  decide +kernel
def t192688 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192688_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,0,9,11,6,2] [13] [] t192688 = true := by
  decide +kernel
def t192687 : CertTree := (.conflictDup 3 6 7 9)
theorem t192687_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,11,9,13,6,2] [] [] t192687 = true := by
  decide +kernel
def t192686 : CertTree := (.conflictDup 0 4 5 8)
theorem t192686_ok : checkTreeNode 12 85 14 [1,3,13,10,5,7,11,9,0,6,2] [] [] t192686 = true := by
  decide +kernel
def t192685 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192685_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,11,9,0,6,2] [13] [] t192685 = true := by
  decide +kernel
def t192684 : CertTree := (.conflictDup 4 7 8 11)
theorem t192684_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,9,10,13,6,2] [] [] t192684 = true := by
  decide +kernel
def t192683 : CertTree := (.advance 1 3 t204168)
theorem t192683_ok : checkTreeNode 12 85 14 [1,3,11,13,5,7,9,10,0,6,2] [] [] t192683 = true := by
  dsimp only [t192683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204168_ok]
  decide +kernel
def t192682 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192682_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,9,10,0,6,2] [13] [] t192682 = true := by
  decide +kernel
def t192681 : CertTree := (.conflictDup 3 6 6 8)
theorem t192681_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,9,13,11,6,2] [] [] t192681 = true := by
  decide +kernel
def t192680 : CertTree := (.conflictDup 0 3 8 10)
theorem t192680_ok : checkTreeNode 12 85 14 [1,3,13,10,5,7,9,0,11,6,2] [] [] t192680 = true := by
  decide +kernel
def t192679 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192679_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,9,0,11,6,2] [13] [] t192679 = true := by
  decide +kernel
def t192678 : CertTree := (.conflictDup 4 7 8 11)
theorem t192678_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,9,11,13,6,2] [] [] t192678 = true := by
  decide +kernel
def t192677 : CertTree := (.conflictDup 0 4 5 8)
theorem t192677_ok : checkTreeNode 12 85 14 [1,3,13,10,5,7,9,11,0,6,2] [] [] t192677 = true := by
  decide +kernel
def t192676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192676_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,9,11,0,6,2] [13] [] t192676 = true := by
  decide +kernel
def t169234 : CertTree := (.conflictDup 4 6 8 10)
theorem t169234_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,9,7,11,6,2] [] [] t169234 = true := by
  decide +kernel
def t169233 : CertTree := (.conflictDup 0 4 7 11)
theorem t169233_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,9,7,11,6,2] [] [] t169233 = true := by
  decide +kernel
def t169232 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169232_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,9,7,11,6,2] [12] [] t169232 = true := by
  decide +kernel
def t169231 : CertTree := (.conflictDup 4 6 8 10)
theorem t169231_ok : checkTreeNode 12 85 13 [1,3,10,0,5,12,9,7,11,6,2] [] [] t169231 = true := by
  decide +kernel
def t169230 : CertTree := (.conflictDup 3 5 8 10)
theorem t169230_ok : checkTreeNode 12 85 13 [1,3,10,12,5,0,9,7,11,6,2] [] [] t169230 = true := by
  decide +kernel
def t169229 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t169229_ok : checkTreeNode 12 85 13 [1,3,10,0,5,0,9,7,11,6,2] [12] [] t169229 = true := by
  decide +kernel
def t169228 : CertTree := (.conflictDup 3 6 7 10)
theorem t169228_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,10,7,12,6,2] [] [] t169228 = true := by
  decide +kernel
def t169227 : CertTree := (.conflictDup 1 4 5 8)
theorem t169227_ok : checkTreeNode 12 85 13 [1,3,12,11,5,9,10,7,0,6,2] [] [] t169227 = true := by
  decide +kernel
def t169226 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169226_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,10,7,0,6,2] [12] [] t169226 = true := by
  decide +kernel
def t169225 : CertTree := (.conflictDup 5 7 8 11)
theorem t169225_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,11,7,12,6,2] [] [] t169225 = true := by
  decide +kernel
def t169224 : CertTree := (.conflictDup 2 5 5 8)
theorem t169224_ok : checkTreeNode 12 85 13 [1,3,12,10,5,9,11,7,0,6,2] [] [] t169224 = true := by
  decide +kernel
def t169223 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169223_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,11,7,0,6,2] [12] [] t169223 = true := by
  decide +kernel
def t169222 : CertTree := (.conflictDup 3 6 7 10)
theorem t169222_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,10,7,12,6,2] [] [] t169222 = true := by
  decide +kernel
def t169221 : CertTree := (.conflictDup 2 4 5 7)
theorem t169221_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,10,7,0,6,2] [] [] t169221 = true := by
  decide +kernel
def t169220 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169220_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,10,7,0,6,2] [12] [] t169220 = true := by
  decide +kernel
def t169219 : CertTree := (.conflictDup 6 8 8 10)
theorem t169219_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,11,7,12,6,2] [] [] t169219 = true := by
  decide +kernel
def t169218 : CertTree := (.conflictDup 2 4 5 7)
theorem t169218_ok : checkTreeNode 12 85 13 [1,3,12,9,5,10,11,7,0,6,2] [] [] t169218 = true := by
  decide +kernel
def t169217 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169217_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,11,7,0,6,2] [12] [] t169217 = true := by
  decide +kernel
def t169216 : CertTree := (.advance 0 3 t192714)
theorem t169216_ok : checkTreeNode 12 85 13 [1,3,9,0,5,11,10,7,0,6,2] [] [] t169216 = true := by
  dsimp only [t169216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192714_ok]
  decide +kernel
def t169215 : CertTree := (.advance 0 3 t192713)
theorem t169215_ok : checkTreeNode 12 85 13 [1,3,9,11,5,0,10,7,0,6,2] [] [] t169215 = true := by
  dsimp only [t169215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192713_ok]
  decide +kernel
def t169214 : CertTree := (.advance 0 3 t192712)
theorem t169214_ok : checkTreeNode 12 85 13 [1,3,9,0,5,10,0,7,11,6,2] [] [] t169214 = true := by
  dsimp only [t169214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192712_ok]
  decide +kernel
def t169213 : CertTree := (.advance 0 3 t192711)
theorem t169213_ok : checkTreeNode 12 85 13 [1,3,9,0,5,10,11,7,0,6,2] [] [] t169213 = true := by
  dsimp only [t169213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192711_ok]
  decide +kernel
def t169212 : CertTree := (.advance 0 3 t192710)
theorem t169212_ok : checkTreeNode 12 85 13 [1,3,9,10,5,0,11,7,0,6,2] [] [] t169212 = true := by
  dsimp only [t169212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192710_ok]
  decide +kernel
def t169211 : CertTree := (.conflictDup 4 6 8 11)
theorem t169211_ok : checkTreeNode 12 85 13 [1,3,10,0,5,12,7,11,9,6,2] [] [] t169211 = true := by
  decide +kernel
def t169210 : CertTree := (.conflictDup 3 5 8 11)
theorem t169210_ok : checkTreeNode 12 85 13 [1,3,10,12,5,0,7,11,9,6,2] [] [] t169210 = true := by
  decide +kernel
def t169209 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t169209_ok : checkTreeNode 12 85 13 [1,3,10,0,5,0,7,11,9,6,2] [12] [] t169209 = true := by
  decide +kernel
def t169208 : CertTree := (.conflictDup 1 5 7 11)
theorem t169208_ok : checkTreeNode 12 85 13 [1,3,10,11,5,0,7,12,9,6,2] [] [] t169208 = true := by
  decide +kernel
def t169207 : CertTree := (.conflictDup 4 6 8 11)
theorem t169207_ok : checkTreeNode 12 85 13 [1,3,10,11,5,12,7,0,9,6,2] [] [] t169207 = true := by
  decide +kernel
def t169206 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t169206_ok : checkTreeNode 12 85 13 [1,3,10,11,5,0,7,0,9,6,2] [12] [] t169206 = true := by
  decide +kernel
def t169205 : CertTree := (.conflictDup 5 7 8 11)
theorem t169205_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,7,9,11,6,2] [] [] t169205 = true := by
  decide +kernel
def t169204 : CertTree := (.conflictDup 0 4 7 10)
theorem t169204_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,7,9,11,6,2] [] [] t169204 = true := by
  decide +kernel
def t169203 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169203_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,7,9,11,6,2] [12] [] t169203 = true := by
  decide +kernel
def t169202 : CertTree := (.conflictDup 5 7 8 11)
theorem t169202_ok : checkTreeNode 12 85 13 [1,3,10,0,5,12,7,9,11,6,2] [] [] t169202 = true := by
  decide +kernel
def t169201 : CertTree := (.conflictDup 3 5 8 10)
theorem t169201_ok : checkTreeNode 12 85 13 [1,3,10,12,5,0,7,9,11,6,2] [] [] t169201 = true := by
  decide +kernel
def t169200 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t169200_ok : checkTreeNode 12 85 13 [1,3,10,0,5,0,7,9,11,6,2] [12] [] t169200 = true := by
  decide +kernel
def t169199 : CertTree := (.conflictDup 6 8 8 11)
theorem t169199_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,12,11,6,2] [] [] t169199 = true := by
  decide +kernel
def t169198 : CertTree := (.conflictDup 0 3 5 7)
theorem t169198_ok : checkTreeNode 12 85 13 [1,3,12,10,5,9,7,0,11,6,2] [] [] t169198 = true := by
  decide +kernel
def t169197 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169197_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,0,11,6,2] [12] [] t169197 = true := by
  decide +kernel
def t169196 : CertTree := (.conflictDup 6 8 8 10)
theorem t169196_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,11,12,6,2] [] [] t169196 = true := by
  decide +kernel
def t169195 : CertTree := (.conflictDup 2 5 5 8)
theorem t169195_ok : checkTreeNode 12 85 13 [1,3,12,10,5,9,7,11,0,6,2] [] [] t169195 = true := by
  decide +kernel
def t169194 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169194_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,11,0,6,2] [12] [] t169194 = true := by
  decide +kernel
def t169193 : CertTree := (.conflictDup 5 7 8 10)
theorem t169193_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,7,10,12,6,2] [] [] t169193 = true := by
  decide +kernel
def t169192 : CertTree := (.conflictDup 0 3 4 6)
theorem t169192_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,7,10,0,6,2] [] [] t169192 = true := by
  decide +kernel
def t169191 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169191_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,7,10,0,6,2] [12] [] t169191 = true := by
  decide +kernel
def t169190 : CertTree := (.conflictDup 6 8 8 10)
theorem t169190_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,7,11,12,6,2] [] [] t169190 = true := by
  decide +kernel
def t169189 : CertTree := (.conflictDup 1 3 4 6)
theorem t169189_ok : checkTreeNode 12 85 13 [1,3,12,9,5,10,7,11,0,6,2] [] [] t169189 = true := by
  decide +kernel
def t169188 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169188_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,7,11,0,6,2] [12] [] t169188 = true := by
  decide +kernel
def t169187 : CertTree := (.advance 0 3 t192709)
theorem t169187_ok : checkTreeNode 12 85 13 [1,3,9,0,5,11,7,10,0,6,2] [] [] t169187 = true := by
  dsimp only [t169187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192709_ok]
  decide +kernel
def t169186 : CertTree := (.advance 0 3 t192708)
theorem t169186_ok : checkTreeNode 12 85 13 [1,3,9,11,5,0,7,10,0,6,2] [] [] t169186 = true := by
  dsimp only [t169186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192708_ok]
  decide +kernel
def t169185 : CertTree := (.advance 0 3 t192707)
theorem t169185_ok : checkTreeNode 12 85 13 [1,3,9,0,5,10,7,11,0,6,2] [] [] t169185 = true := by
  dsimp only [t169185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192707_ok]
  decide +kernel
def t169184 : CertTree := (.advance 0 3 t192706)
theorem t169184_ok : checkTreeNode 12 85 13 [1,3,9,10,5,0,7,11,0,6,2] [] [] t169184 = true := by
  dsimp only [t169184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192706_ok]
  decide +kernel
def t169183 : CertTree := (.branch false t192703 [(2,t192704),(3,t192705)])
theorem t169183_ok : checkTreeNode 12 85 13 [1,3,0,0,5,7,11,10,9,6,2] [] [] t169183 = true := by
  dsimp only [t169183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192703_ok,t192704_ok,t192705_ok]
  decide +kernel
def t169182 : CertTree := (.branch false t192700 [(2,t192701),(6,t192702)])
theorem t169182_ok : checkTreeNode 12 85 13 [1,3,0,11,5,7,0,10,9,6,2] [] [] t169182 = true := by
  dsimp only [t169182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192700_ok,t192701_ok,t192702_ok]
  decide +kernel
def t169181 : CertTree := (.branch false t192697 [(3,t192698),(6,t192699)])
theorem t169181_ok : checkTreeNode 12 85 13 [1,3,11,0,5,7,0,9,10,6,2] [] [] t169181 = true := by
  dsimp only [t169181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192697_ok,t192698_ok,t192699_ok]
  decide +kernel
def t169180 : CertTree := (.branch false t192694 [(2,t192695),(8,t192696)])
theorem t169180_ok : checkTreeNode 12 85 13 [1,3,0,11,5,7,10,9,0,6,2] [] [] t169180 = true := by
  dsimp only [t169180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192694_ok,t192695_ok,t192696_ok]
  decide +kernel
def t169179 : CertTree := (.branch false t192691 [(3,t192692),(8,t192693)])
theorem t169179_ok : checkTreeNode 12 85 13 [1,3,11,0,5,7,10,9,0,6,2] [] [] t169179 = true := by
  dsimp only [t169179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192691_ok,t192692_ok,t192693_ok]
  decide +kernel
def t169178 : CertTree := (.branch false t192688 [(2,t192689),(6,t192690)])
theorem t169178_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,0,9,11,6,2] [] [] t169178 = true := by
  dsimp only [t169178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192688_ok,t192689_ok,t192690_ok]
  decide +kernel
def t169177 : CertTree := (.branch false t192685 [(2,t192686),(8,t192687)])
theorem t169177_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,11,9,0,6,2] [] [] t169177 = true := by
  dsimp only [t169177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192685_ok,t192686_ok,t192687_ok]
  decide +kernel
def t169176 : CertTree := (.branch false t192682 [(3,t192683),(8,t192684)])
theorem t169176_ok : checkTreeNode 12 85 13 [1,3,11,0,5,7,9,10,0,6,2] [] [] t169176 = true := by
  dsimp only [t169176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192682_ok,t192683_ok,t192684_ok]
  decide +kernel
def t169175 : CertTree := (.branch false t192679 [(2,t192680),(7,t192681)])
theorem t169175_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,9,0,11,6,2] [] [] t169175 = true := by
  dsimp only [t169175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192679_ok,t192680_ok,t192681_ok]
  decide +kernel
def t169174 : CertTree := (.branch false t192676 [(2,t192677),(8,t192678)])
theorem t169174_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,9,11,0,6,2] [] [] t169174 = true := by
  dsimp only [t169174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192676_ok,t192677_ok,t192678_ok]
  decide +kernel
def t133942 : CertTree := (.conflictDup 5 7 8 11)
theorem t133942_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,9,7,11,6,2] [] [] t133942 = true := by
  decide +kernel
def t133941 : CertTree := (.conflictDup 3 5 6 8)
theorem t133941_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,9,7,0,6,2] [] [] t133941 = true := by
  decide +kernel
def t133940 : CertTree := (.conflictDup 0 3 4 6)
theorem t133940_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,9,7,0,6,2] [] [] t133940 = true := by
  decide +kernel
def t133939 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133939_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,9,7,0,6,2] [11] [] t133939 = true := by
  decide +kernel
def t133938 : CertTree := (.branch false t169232 [(2,t169233),(5,t169234)])
theorem t133938_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,9,7,11,6,2] [] [] t133938 = true := by
  dsimp only [t133938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169232_ok,t169233_ok,t169234_ok]
  decide +kernel
def t133937 : CertTree := (.conflictDup 4 6 6 8)
theorem t133937_ok : checkTreeNode 12 85 12 [1,3,0,10,5,11,9,7,0,6,2] [] [] t133937 = true := by
  decide +kernel
def t133936 : CertTree := (.conflictDup 0 3 3 5)
theorem t133936_ok : checkTreeNode 12 85 12 [1,3,11,10,5,0,9,7,0,6,2] [] [] t133936 = true := by
  decide +kernel
def t133935 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133935_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,9,7,0,6,2] [11] [] t133935 = true := by
  decide +kernel
def t133934 : CertTree := (.branch false t169229 [(3,t169230),(5,t169231)])
theorem t133934_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,9,7,11,6,2] [] [] t133934 = true := by
  dsimp only [t133934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169229_ok,t169230_ok,t169231_ok]
  decide +kernel
def t133933 : CertTree := (.conflictDup 4 6 6 8)
theorem t133933_ok : checkTreeNode 12 85 12 [1,3,10,0,5,11,9,7,0,6,2] [] [] t133933 = true := by
  decide +kernel
def t133932 : CertTree := (.conflictDup 3 5 6 8)
theorem t133932_ok : checkTreeNode 12 85 12 [1,3,10,11,5,0,9,7,0,6,2] [] [] t133932 = true := by
  decide +kernel
def t133931 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t133931_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,9,7,0,6,2] [11] [] t133931 = true := by
  decide +kernel
def t133930 : CertTree := (.conflictDup 6 8 8 11)
theorem t133930_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,11,7,10,6,2] [] [] t133930 = true := by
  decide +kernel
def t133929 : CertTree := (.conflictDup 3 5 8 10)
theorem t133929_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,0,7,10,6,2] [] [] t133929 = true := by
  decide +kernel
def t133928 : CertTree := (.conflictDup 1 3 4 6)
theorem t133928_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,0,7,10,6,2] [] [] t133928 = true := by
  decide +kernel
def t133927 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133927_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,0,7,10,6,2] [11] [] t133927 = true := by
  decide +kernel
def t133926 : CertTree := (.conflictDup 5 7 8 11)
theorem t133926_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,10,7,11,6,2] [] [] t133926 = true := by
  decide +kernel
def t133925 : CertTree := (.branch false t169226 [(2,t169227),(8,t169228)])
theorem t133925_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,10,7,0,6,2] [] [] t133925 = true := by
  dsimp only [t133925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169226_ok,t169227_ok,t169228_ok]
  decide +kernel
def t133924 : CertTree := (.conflictDup 1 3 4 6)
theorem t133924_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,10,7,0,6,2] [] [] t133924 = true := by
  decide +kernel
def t133923 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133923_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,10,7,0,6,2] [11] [] t133923 = true := by
  decide +kernel
def t133922 : CertTree := (.conflictDup 3 6 7 10)
theorem t133922_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,0,7,11,6,2] [] [] t133922 = true := by
  decide +kernel
def t133921 : CertTree := (.branch false t169223 [(2,t169224),(8,t169225)])
theorem t133921_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,11,7,0,6,2] [] [] t133921 = true := by
  dsimp only [t133921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169223_ok,t169224_ok,t169225_ok]
  decide +kernel
def t133920 : CertTree := (.conflictDup 1 3 4 6)
theorem t133920_ok : checkTreeNode 12 85 12 [1,3,11,10,5,9,0,7,0,6,2] [] [] t133920 = true := by
  decide +kernel
def t133919 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133919_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,0,7,0,6,2] [11] [] t133919 = true := by
  decide +kernel
def t133918 : CertTree := (.conflictDup 6 8 8 11)
theorem t133918_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,11,7,10,6,2] [] [] t133918 = true := by
  decide +kernel
def t133917 : CertTree := (.conflictDup 4 6 8 10)
theorem t133917_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,0,7,10,6,2] [] [] t133917 = true := by
  decide +kernel
def t133916 : CertTree := (.conflictDup 2 5 7 11)
theorem t133916_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,0,7,10,6,2] [] [] t133916 = true := by
  decide +kernel
def t133915 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133915_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,0,7,10,6,2] [11] [] t133915 = true := by
  decide +kernel
def t133914 : CertTree := (.conflictDup 6 8 8 10)
theorem t133914_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,10,7,11,6,2] [] [] t133914 = true := by
  decide +kernel
def t133913 : CertTree := (.branch false t169220 [(2,t169221),(8,t169222)])
theorem t133913_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,10,7,0,6,2] [] [] t133913 = true := by
  dsimp only [t133913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169220_ok,t169221_ok,t169222_ok]
  decide +kernel
def t133912 : CertTree := (.conflictDup 1 3 3 5)
theorem t133912_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,10,7,0,6,2] [] [] t133912 = true := by
  decide +kernel
def t133911 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133911_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,10,7,0,6,2] [11] [] t133911 = true := by
  decide +kernel
def t133910 : CertTree := (.conflictDup 3 6 7 10)
theorem t133910_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,0,7,11,6,2] [] [] t133910 = true := by
  decide +kernel
def t133909 : CertTree := (.branch false t169217 [(2,t169218),(8,t169219)])
theorem t133909_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,11,7,0,6,2] [] [] t133909 = true := by
  dsimp only [t133909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169217_ok,t169218_ok,t169219_ok]
  decide +kernel
def t133908 : CertTree := (.conflictDup 0 3 4 6)
theorem t133908_ok : checkTreeNode 12 85 12 [1,3,11,9,5,10,0,7,0,6,2] [] [] t133908 = true := by
  decide +kernel
def t133907 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133907_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,0,7,0,6,2] [11] [] t133907 = true := by
  decide +kernel
def t133906 : CertTree := (.conflictDup 6 8 8 10)
theorem t133906_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,10,7,11,6,2] [] [] t133906 = true := by
  decide +kernel
def t133905 : CertTree := (.advance 1 3 t169216)
theorem t133905_ok : checkTreeNode 12 85 12 [1,3,9,0,5,11,10,7,0,6,2] [] [] t133905 = true := by
  dsimp only [t133905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169216_ok]
  decide +kernel
def t133904 : CertTree := (.advance 1 3 t169215)
theorem t133904_ok : checkTreeNode 12 85 12 [1,3,9,11,5,0,10,7,0,6,2] [] [] t133904 = true := by
  dsimp only [t133904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169215_ok]
  decide +kernel
def t133903 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t133903_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,10,7,0,6,2] [11] [] t133903 = true := by
  decide +kernel
def t133902 : CertTree := (.advance 1 3 t169214)
theorem t133902_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,0,7,11,6,2] [] [] t133902 = true := by
  dsimp only [t133902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169214_ok]
  decide +kernel
def t133901 : CertTree := (.advance 1 3 t169213)
theorem t133901_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,11,7,0,6,2] [] [] t133901 = true := by
  dsimp only [t133901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169213_ok]
  decide +kernel
def t133900 : CertTree := (.dual 1 [(1,p 0x94a439ce)] [])
theorem t133900_ok : checkTreeNode 12 85 12 [1,3,9,11,5,10,0,7,0,6,2] [] [] t133900 = true := by
  decide +kernel
def t133899 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t133899_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,0,7,0,6,2] [11] [] t133899 = true := by
  decide +kernel
def t133898 : CertTree := (.conflictDup 2 4 8 11)
theorem t133898_ok : checkTreeNode 12 85 12 [1,3,9,10,5,0,0,7,11,6,2] [] [] t133898 = true := by
  decide +kernel
def t133897 : CertTree := (.advance 1 3 t169212)
theorem t133897_ok : checkTreeNode 12 85 12 [1,3,9,10,5,0,11,7,0,6,2] [] [] t133897 = true := by
  dsimp only [t133897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169212_ok]
  decide +kernel
def t133896 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t133896_ok : checkTreeNode 12 85 12 [1,3,9,10,5,11,0,7,0,6,2] [] [] t133896 = true := by
  decide +kernel
def t133895 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t133895_ok : checkTreeNode 12 85 12 [1,3,9,10,5,0,0,7,0,6,2] [11] [] t133895 = true := by
  decide +kernel
def t133894 : CertTree := (.branch false t169209 [(3,t169210),(5,t169211)])
theorem t133894_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,7,11,9,6,2] [] [] t133894 = true := by
  dsimp only [t133894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169209_ok,t169210_ok,t169211_ok]
  decide +kernel
def t133893 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t133893_ok : checkTreeNode 12 85 12 [1,3,10,0,5,11,7,0,9,6,2] [] [] t133893 = true := by
  decide +kernel
def t133892 : CertTree := (.branch false t169206 [(5,t169207),(7,t169208)])
theorem t133892_ok : checkTreeNode 12 85 12 [1,3,10,11,5,0,7,0,9,6,2] [] [] t133892 = true := by
  dsimp only [t133892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169206_ok,t169207_ok,t169208_ok]
  decide +kernel
def t133891 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t133891_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,7,0,9,6,2] [11] [] t133891 = true := by
  decide +kernel
def t133890 : CertTree := (.conflictDup 5 7 8 10)
theorem t133890_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,7,9,11,6,2] [] [] t133890 = true := by
  decide +kernel
def t133889 : CertTree := (.conflictDup 3 5 6 8)
theorem t133889_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,7,9,0,6,2] [] [] t133889 = true := by
  decide +kernel
def t133888 : CertTree := (.conflictDup 0 3 4 6)
theorem t133888_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,7,9,0,6,2] [] [] t133888 = true := by
  decide +kernel
def t133887 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133887_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,7,9,0,6,2] [11] [] t133887 = true := by
  decide +kernel
def t133886 : CertTree := (.branch false t169203 [(2,t169204),(5,t169205)])
theorem t133886_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,7,9,11,6,2] [] [] t133886 = true := by
  dsimp only [t133886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169203_ok,t169204_ok,t169205_ok]
  decide +kernel
def t133885 : CertTree := (.conflictDup 4 6 6 8)
theorem t133885_ok : checkTreeNode 12 85 12 [1,3,0,10,5,11,7,9,0,6,2] [] [] t133885 = true := by
  decide +kernel
def t133884 : CertTree := (.conflictDup 0 3 3 5)
theorem t133884_ok : checkTreeNode 12 85 12 [1,3,11,10,5,0,7,9,0,6,2] [] [] t133884 = true := by
  decide +kernel
def t133883 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133883_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,7,9,0,6,2] [11] [] t133883 = true := by
  decide +kernel
def t133882 : CertTree := (.branch false t169200 [(3,t169201),(5,t169202)])
theorem t133882_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,7,9,11,6,2] [] [] t133882 = true := by
  dsimp only [t133882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169200_ok,t169201_ok,t169202_ok]
  decide +kernel
def t133881 : CertTree := (.conflictDup 4 6 6 8)
theorem t133881_ok : checkTreeNode 12 85 12 [1,3,10,0,5,11,7,9,0,6,2] [] [] t133881 = true := by
  decide +kernel
def t133880 : CertTree := (.conflictDup 3 5 6 8)
theorem t133880_ok : checkTreeNode 12 85 12 [1,3,10,11,5,0,7,9,0,6,2] [] [] t133880 = true := by
  decide +kernel
def t133879 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t133879_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,7,9,0,6,2] [11] [] t133879 = true := by
  decide +kernel
def t133878 : CertTree := (.conflictDup 6 8 8 10)
theorem t133878_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,10,11,6,2] [] [] t133878 = true := by
  decide +kernel
def t133877 : CertTree := (.conflictDup 3 5 5 7)
theorem t133877_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,7,10,0,6,2] [] [] t133877 = true := by
  decide +kernel
def t133876 : CertTree := (.conflictDup 1 3 4 6)
theorem t133876_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,7,10,0,6,2] [] [] t133876 = true := by
  decide +kernel
def t133875 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133875_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,10,0,6,2] [11] [] t133875 = true := by
  decide +kernel
def t133874 : CertTree := (.branch false t169197 [(2,t169198),(7,t169199)])
theorem t133874_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,7,0,11,6,2] [] [] t133874 = true := by
  dsimp only [t133874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169197_ok,t169198_ok,t169199_ok]
  decide +kernel
def t133873 : CertTree := (.branch false t169194 [(2,t169195),(8,t169196)])
theorem t133873_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,7,11,0,6,2] [] [] t133873 = true := by
  dsimp only [t133873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169194_ok,t169195_ok,t169196_ok]
  decide +kernel
def t133872 : CertTree := (.conflictDup 2 4 4 7)
theorem t133872_ok : checkTreeNode 12 85 12 [1,3,11,10,5,9,7,0,0,6,2] [] [] t133872 = true := by
  decide +kernel
def t133871 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133871_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,7,0,0,6,2] [11] [] t133871 = true := by
  decide +kernel
def t133870 : CertTree := (.conflictDup 6 8 8 11)
theorem t133870_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,11,10,6,2] [] [] t133870 = true := by
  decide +kernel
def t133869 : CertTree := (.conflictDup 5 7 8 11)
theorem t133869_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,7,0,10,6,2] [] [] t133869 = true := by
  decide +kernel
def t133868 : CertTree := (.conflictDup 1 3 3 5)
theorem t133868_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,7,0,10,6,2] [] [] t133868 = true := by
  decide +kernel
def t133867 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133867_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,0,10,6,2] [11] [] t133867 = true := by
  decide +kernel
def t133866 : CertTree := (.conflictDup 6 8 8 10)
theorem t133866_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,10,11,6,2] [] [] t133866 = true := by
  decide +kernel
def t133865 : CertTree := (.branch false t169191 [(2,t169192),(8,t169193)])
theorem t133865_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,7,10,0,6,2] [] [] t133865 = true := by
  dsimp only [t133865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169191_ok,t169192_ok,t169193_ok]
  decide +kernel
def t133864 : CertTree := (.conflictDup 1 3 3 5)
theorem t133864_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,7,10,0,6,2] [] [] t133864 = true := by
  decide +kernel
def t133863 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133863_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,10,0,6,2] [11] [] t133863 = true := by
  decide +kernel
def t133862 : CertTree := (.conflictDup 5 7 8 10)
theorem t133862_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,7,0,11,6,2] [] [] t133862 = true := by
  decide +kernel
def t133861 : CertTree := (.branch false t169188 [(2,t169189),(8,t169190)])
theorem t133861_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,7,11,0,6,2] [] [] t133861 = true := by
  dsimp only [t133861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169188_ok,t169189_ok,t169190_ok]
  decide +kernel
def t133860 : CertTree := (.conflictDup 0 3 4 6)
theorem t133860_ok : checkTreeNode 12 85 12 [1,3,11,9,5,10,7,0,0,6,2] [] [] t133860 = true := by
  decide +kernel
def t133859 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133859_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,7,0,0,6,2] [11] [] t133859 = true := by
  decide +kernel
def t133858 : CertTree := (.conflictDup 6 8 8 11)
theorem t133858_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,11,10,6,2] [] [] t133858 = true := by
  decide +kernel
def t133857 : CertTree := (.conflictDup 5 7 8 11)
theorem t133857_ok : checkTreeNode 12 85 12 [1,3,9,0,5,11,7,0,10,6,2] [] [] t133857 = true := by
  decide +kernel
def t133856 : CertTree := (.conflictDup 3 5 8 10)
theorem t133856_ok : checkTreeNode 12 85 12 [1,3,9,11,5,0,7,0,10,6,2] [] [] t133856 = true := by
  decide +kernel
def t133855 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t133855_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,0,10,6,2] [11] [] t133855 = true := by
  decide +kernel
def t133854 : CertTree := (.conflictDup 6 8 8 10)
theorem t133854_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,10,11,6,2] [] [] t133854 = true := by
  decide +kernel
def t133853 : CertTree := (.advance 1 3 t169187)
theorem t133853_ok : checkTreeNode 12 85 12 [1,3,9,0,5,11,7,10,0,6,2] [] [] t133853 = true := by
  dsimp only [t133853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169187_ok]
  decide +kernel
def t133852 : CertTree := (.advance 1 3 t169186)
theorem t133852_ok : checkTreeNode 12 85 12 [1,3,9,11,5,0,7,10,0,6,2] [] [] t133852 = true := by
  dsimp only [t133852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169186_ok]
  decide +kernel
def t133851 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t133851_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,10,0,6,2] [11] [] t133851 = true := by
  decide +kernel
def t133850 : CertTree := (.conflictDup 5 7 8 10)
theorem t133850_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,7,0,11,6,2] [] [] t133850 = true := by
  decide +kernel
def t133849 : CertTree := (.advance 1 3 t169185)
theorem t133849_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,7,11,0,6,2] [] [] t133849 = true := by
  dsimp only [t133849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169185_ok]
  decide +kernel
def t133848 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t133848_ok : checkTreeNode 12 85 12 [1,3,9,11,5,10,7,0,0,6,2] [] [] t133848 = true := by
  decide +kernel
def t133847 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t133847_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,7,0,0,6,2] [11] [] t133847 = true := by
  decide +kernel
def t133846 : CertTree := (.conflictDup 2 4 8 11)
theorem t133846_ok : checkTreeNode 12 85 12 [1,3,9,10,5,0,7,0,11,6,2] [] [] t133846 = true := by
  decide +kernel
def t133845 : CertTree := (.advance 1 3 t169184)
theorem t133845_ok : checkTreeNode 12 85 12 [1,3,9,10,5,0,7,11,0,6,2] [] [] t133845 = true := by
  dsimp only [t133845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169184_ok]
  decide +kernel
def t133844 : CertTree := (.conflictDup 0 4 4 7)
theorem t133844_ok : checkTreeNode 12 85 12 [1,3,9,10,5,11,7,0,0,6,2] [] [] t133844 = true := by
  decide +kernel
def t133843 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t133843_ok : checkTreeNode 12 85 12 [1,3,9,10,5,0,7,0,0,6,2] [11] [] t133843 = true := by
  decide +kernel
def t133842 : CertTree := (.advance 4 6 t169183)
theorem t133842_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,11,10,9,6,2] [] [] t133842 = true := by
  dsimp only [t133842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169183_ok]
  decide +kernel
def t133841 : CertTree := (.advance 4 6 t169182)
theorem t133841_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,0,10,9,6,2] [] [] t133841 = true := by
  dsimp only [t133841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169182_ok]
  decide +kernel
def t133840 : CertTree := (.conflictDup 0 3 8 10)
theorem t133840_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,0,10,9,6,2] [] [] t133840 = true := by
  decide +kernel
def t133839 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133839_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,0,10,9,6,2] [11] [] t133839 = true := by
  decide +kernel
def t133838 : CertTree := (.conflictDup 5 7 8 11)
theorem t133838_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,11,9,10,6,2] [] [] t133838 = true := by
  decide +kernel
def t133837 : CertTree := (.conflictDup 3 5 8 10)
theorem t133837_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,0,9,10,6,2] [] [] t133837 = true := by
  decide +kernel
def t133836 : CertTree := (.advance 4 6 t169181)
theorem t133836_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,0,9,10,6,2] [] [] t133836 = true := by
  dsimp only [t133836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169181_ok]
  decide +kernel
def t133835 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133835_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,0,9,10,6,2] [11] [] t133835 = true := by
  decide +kernel
def t133834 : CertTree := (.conflictDup 6 8 8 11)
theorem t133834_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,10,9,11,6,2] [] [] t133834 = true := by
  decide +kernel
def t133833 : CertTree := (.advance 4 6 t169180)
theorem t133833_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,10,9,0,6,2] [] [] t133833 = true := by
  dsimp only [t133833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169180_ok]
  decide +kernel
def t133832 : CertTree := (.advance 4 6 t169179)
theorem t133832_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,10,9,0,6,2] [] [] t133832 = true := by
  dsimp only [t133832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169179_ok]
  decide +kernel
def t133831 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133831_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,10,9,0,6,2] [11] [] t133831 = true := by
  decide +kernel
def t133830 : CertTree := (.advance 4 6 t169178)
theorem t133830_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,0,9,11,6,2] [] [] t133830 = true := by
  dsimp only [t133830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169178_ok]
  decide +kernel
def t133829 : CertTree := (.advance 4 6 t169177)
theorem t133829_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,11,9,0,6,2] [] [] t133829 = true := by
  dsimp only [t133829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169177_ok]
  decide +kernel
def t133828 : CertTree := (.conflictDup 0 3 3 5)
theorem t133828_ok : checkTreeNode 12 85 12 [1,3,11,10,5,7,0,9,0,6,2] [] [] t133828 = true := by
  decide +kernel
def t133827 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133827_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,0,9,0,6,2] [11] [] t133827 = true := by
  decide +kernel
def t133826 : CertTree := (.conflictDup 6 8 8 11)
theorem t133826_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,9,10,11,6,2] [] [] t133826 = true := by
  decide +kernel
def t133825 : CertTree := (.conflictDup 3 5 5 7)
theorem t133825_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,9,10,0,6,2] [] [] t133825 = true := by
  decide +kernel
def t133824 : CertTree := (.advance 4 6 t169176)
theorem t133824_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,9,10,0,6,2] [] [] t133824 = true := by
  dsimp only [t133824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169176_ok]
  decide +kernel
def t133823 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133823_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,9,10,0,6,2] [11] [] t133823 = true := by
  decide +kernel
def t133822 : CertTree := (.advance 4 6 t169175)
theorem t133822_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,9,0,11,6,2] [] [] t133822 = true := by
  dsimp only [t133822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169175_ok]
  decide +kernel
def t133821 : CertTree := (.advance 4 6 t169174)
theorem t133821_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,9,11,0,6,2] [] [] t133821 = true := by
  dsimp only [t133821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169174_ok]
  decide +kernel
def t133820 : CertTree := (.conflictDup 2 4 4 7)
theorem t133820_ok : checkTreeNode 12 85 12 [1,3,11,10,5,7,9,0,0,6,2] [] [] t133820 = true := by
  decide +kernel
def t133819 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133819_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,9,0,0,6,2] [11] [] t133819 = true := by
  decide +kernel
def t133818 : CertTree := (.conflictDup 3 6 7 9)
theorem t133818_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,11,10,6,2] [] [] t133818 = true := by
  decide +kernel
def t133817 : CertTree := (.conflictDup 5 7 8 11)
theorem t133817_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,11,0,10,6,2] [] [] t133817 = true := by
  decide +kernel
def t133816 : CertTree := (.conflictDup 1 3 3 5)
theorem t133816_ok : checkTreeNode 12 85 12 [1,3,11,9,5,7,0,0,10,6,2] [] [] t133816 = true := by
  decide +kernel
def t133815 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t133815_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,0,10,6,2] [11] [] t133815 = true := by
  decide +kernel
def t133814 : CertTree := (.conflictDup 3 6 7 9)
theorem t133814_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,10,11,6,2] [] [] t133814 = true := by
  decide +kernel
def t133813 : CertTree := (.conflictDup 3 6 6 8)
theorem t133813_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,11,10,0,6,2] [] [] t133813 = true := by
  decide +kernel
def t133812 : CertTree := (.conflictDup 1 3 3 5)
theorem t133812_ok : checkTreeNode 12 85 12 [1,3,11,9,5,7,0,10,0,6,2] [] [] t133812 = true := by
  decide +kernel
def t133811 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133811_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,10,0,6,2] [11] [] t133811 = true := by
  decide +kernel
def t133810 : CertTree := (.conflictDup 5 7 8 10)
theorem t133810_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,10,0,11,6,2] [] [] t133810 = true := by
  decide +kernel
def t133809 : CertTree := (.conflictDup 3 6 6 8)
theorem t133809_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,10,11,0,6,2] [] [] t133809 = true := by
  decide +kernel
def t133808 : CertTree := (.conflictDup 1 3 3 5)
theorem t133808_ok : checkTreeNode 12 85 12 [1,3,11,9,5,7,10,0,0,6,2] [] [] t133808 = true := by
  decide +kernel
def t133807 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133807_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,10,0,0,6,2] [11] [] t133807 = true := by
  decide +kernel
def t95578 : CertTree := (.conflictDup 6 8 8 11)
theorem t95578_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,10,7,9,6,2] [] [] t95578 = true := by
  decide +kernel
def t95577 : CertTree := (.conflictDup 4 6 8 10)
theorem t95577_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,0,7,9,6,2] [] [] t95577 = true := by
  decide +kernel
def t95576 : CertTree := (.conflictDup 3 5 8 10)
theorem t95576_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,0,7,9,6,2] [] [] t95576 = true := by
  decide +kernel
def t95575 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t95575_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,0,7,9,6,2] [] [] t95575 = true := by
  decide +kernel
def t95574 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t95574_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,0,7,9,6,2] [10] [] t95574 = true := by
  decide +kernel
def t95573 : CertTree := (.conflictDup 6 8 8 10)
theorem t95573_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,9,7,10,6,2] [] [] t95573 = true := by
  decide +kernel
def t95572 : CertTree := (.branch false t133939 [(2,t133940),(3,t133941),(8,t133942)])
theorem t95572_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,9,7,0,6,2] [] [] t95572 = true := by
  dsimp only [t95572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133939_ok,t133940_ok,t133941_ok,t133942_ok]
  decide +kernel
def t95571 : CertTree := (.branch false t133935 [(2,t133936),(5,t133937),(8,t133938)])
theorem t95571_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,9,7,0,6,2] [] [] t95571 = true := by
  dsimp only [t95571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133935_ok,t133936_ok,t133937_ok,t133938_ok]
  decide +kernel
def t95570 : CertTree := (.branch false t133931 [(3,t133932),(5,t133933),(8,t133934)])
theorem t95570_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,9,7,0,6,2] [] [] t95570 = true := by
  dsimp only [t95570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133931_ok,t133932_ok,t133933_ok,t133934_ok]
  decide +kernel
def t95569 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95569_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,9,7,0,6,2] [10] [] t95569 = true := by
  decide +kernel
def t95568 : CertTree := (.branch false t133927 [(2,t133928),(3,t133929),(6,t133930)])
theorem t95568_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,0,7,10,6,2] [] [] t95568 = true := by
  dsimp only [t95568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133927_ok,t133928_ok,t133929_ok,t133930_ok]
  decide +kernel
def t95567 : CertTree := (.branch false t133923 [(2,t133924),(3,t133925),(8,t133926)])
theorem t95567_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,10,7,0,6,2] [] [] t95567 = true := by
  dsimp only [t95567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133923_ok,t133924_ok,t133925_ok,t133926_ok]
  decide +kernel
def t95566 : CertTree := (.branch false t133919 [(2,t133920),(6,t133921),(8,t133922)])
theorem t95566_ok : checkTreeNode 12 85 11 [1,3,0,10,5,9,0,7,0,6,2] [] [] t95566 = true := by
  dsimp only [t95566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133919_ok,t133920_ok,t133921_ok,t133922_ok]
  decide +kernel
def t95565 : CertTree := (.conflictDup 0 3 4 6)
theorem t95565_ok : checkTreeNode 12 85 11 [1,3,10,0,5,9,0,7,0,6,2] [] [] t95565 = true := by
  decide +kernel
def t95564 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95564_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,0,7,0,6,2] [10] [] t95564 = true := by
  decide +kernel
def t95563 : CertTree := (.branch false t133915 [(2,t133916),(5,t133917),(6,t133918)])
theorem t95563_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,0,7,10,6,2] [] [] t95563 = true := by
  dsimp only [t95563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133915_ok,t133916_ok,t133917_ok,t133918_ok]
  decide +kernel
def t95562 : CertTree := (.branch false t133911 [(2,t133912),(5,t133913),(8,t133914)])
theorem t95562_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,10,7,0,6,2] [] [] t95562 = true := by
  dsimp only [t95562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133911_ok,t133912_ok,t133913_ok,t133914_ok]
  decide +kernel
def t95561 : CertTree := (.branch false t133907 [(2,t133908),(6,t133909),(8,t133910)])
theorem t95561_ok : checkTreeNode 12 85 11 [1,3,0,9,5,10,0,7,0,6,2] [] [] t95561 = true := by
  dsimp only [t95561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133907_ok,t133908_ok,t133909_ok,t133910_ok]
  decide +kernel
def t95560 : CertTree := (.conflictDup 0 3 3 5)
theorem t95560_ok : checkTreeNode 12 85 11 [1,3,10,9,5,0,0,7,0,6,2] [] [] t95560 = true := by
  decide +kernel
def t95559 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95559_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,0,7,0,6,2] [10] [] t95559 = true := by
  decide +kernel
def t95558 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t95558_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,0,7,10,6,2] [] [] t95558 = true := by
  decide +kernel
def t95557 : CertTree := (.branch false t133903 [(3,t133904),(5,t133905),(8,t133906)])
theorem t95557_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,10,7,0,6,2] [] [] t95557 = true := by
  dsimp only [t95557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133903_ok,t133904_ok,t133905_ok,t133906_ok]
  decide +kernel
def t95556 : CertTree := (.branch false t133899 [(3,t133900),(6,t133901),(8,t133902)])
theorem t95556_ok : checkTreeNode 12 85 11 [1,3,9,0,5,10,0,7,0,6,2] [] [] t95556 = true := by
  dsimp only [t95556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133899_ok,t133900_ok,t133901_ok,t133902_ok]
  decide +kernel
def t95555 : CertTree := (.branch false t133895 [(5,t133896),(6,t133897),(8,t133898)])
theorem t95555_ok : checkTreeNode 12 85 11 [1,3,9,10,5,0,0,7,0,6,2] [] [] t95555 = true := by
  dsimp only [t95555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133895_ok,t133896_ok,t133897_ok,t133898_ok]
  decide +kernel
def t95554 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t95554_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,0,7,0,6,2] [10] [] t95554 = true := by
  decide +kernel
def t95553 : CertTree := (.conflictDup 6 8 8 11)
theorem t95553_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,10,9,6,2] [] [] t95553 = true := by
  decide +kernel
def t95552 : CertTree := (.conflictDup 5 7 8 11)
theorem t95552_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,7,0,9,6,2] [] [] t95552 = true := by
  decide +kernel
def t95551 : CertTree := (.conflictDup 3 5 8 10)
theorem t95551_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,7,0,9,6,2] [] [] t95551 = true := by
  decide +kernel
def t95550 : CertTree := (.branch false t133891 [(3,t133892),(5,t133893),(7,t133894)])
theorem t95550_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,7,0,9,6,2] [] [] t95550 = true := by
  dsimp only [t95550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133891_ok,t133892_ok,t133893_ok,t133894_ok]
  decide +kernel
def t95549 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t95549_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,0,9,6,2] [10] [] t95549 = true := by
  decide +kernel
def t95548 : CertTree := (.conflictDup 6 8 8 10)
theorem t95548_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,9,10,6,2] [] [] t95548 = true := by
  decide +kernel
def t95547 : CertTree := (.branch false t133887 [(2,t133888),(3,t133889),(8,t133890)])
theorem t95547_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,7,9,0,6,2] [] [] t95547 = true := by
  dsimp only [t95547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133887_ok,t133888_ok,t133889_ok,t133890_ok]
  decide +kernel
def t95546 : CertTree := (.branch false t133883 [(2,t133884),(5,t133885),(8,t133886)])
theorem t95546_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,7,9,0,6,2] [] [] t95546 = true := by
  dsimp only [t95546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133883_ok,t133884_ok,t133885_ok,t133886_ok]
  decide +kernel
def t95545 : CertTree := (.branch false t133879 [(3,t133880),(5,t133881),(8,t133882)])
theorem t95545_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,7,9,0,6,2] [] [] t95545 = true := by
  dsimp only [t95545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133879_ok,t133880_ok,t133881_ok,t133882_ok]
  decide +kernel
def t95544 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95544_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,9,0,6,2] [10] [] t95544 = true := by
  decide +kernel
def t95543 : CertTree := (.conflictDup 5 7 8 10)
theorem t95543_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,7,0,10,6,2] [] [] t95543 = true := by
  decide +kernel
def t95542 : CertTree := (.branch false t133875 [(2,t133876),(3,t133877),(8,t133878)])
theorem t95542_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,7,10,0,6,2] [] [] t95542 = true := by
  dsimp only [t95542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133875_ok,t133876_ok,t133877_ok,t133878_ok]
  decide +kernel
def t95541 : CertTree := (.branch false t133871 [(2,t133872),(7,t133873),(8,t133874)])
theorem t95541_ok : checkTreeNode 12 85 11 [1,3,0,10,5,9,7,0,0,6,2] [] [] t95541 = true := by
  dsimp only [t95541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133871_ok,t133872_ok,t133873_ok,t133874_ok]
  decide +kernel
def t95540 : CertTree := (.conflictDup 0 3 4 6)
theorem t95540_ok : checkTreeNode 12 85 11 [1,3,10,0,5,9,7,0,0,6,2] [] [] t95540 = true := by
  decide +kernel
def t95539 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95539_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,7,0,0,6,2] [10] [] t95539 = true := by
  decide +kernel
def t95538 : CertTree := (.branch false t133867 [(2,t133868),(5,t133869),(7,t133870)])
theorem t95538_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,7,0,10,6,2] [] [] t95538 = true := by
  dsimp only [t95538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133867_ok,t133868_ok,t133869_ok,t133870_ok]
  decide +kernel
def t95537 : CertTree := (.branch false t133863 [(2,t133864),(5,t133865),(8,t133866)])
theorem t95537_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,7,10,0,6,2] [] [] t95537 = true := by
  dsimp only [t95537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133863_ok,t133864_ok,t133865_ok,t133866_ok]
  decide +kernel
def t95536 : CertTree := (.branch false t133859 [(2,t133860),(7,t133861),(8,t133862)])
theorem t95536_ok : checkTreeNode 12 85 11 [1,3,0,9,5,10,7,0,0,6,2] [] [] t95536 = true := by
  dsimp only [t95536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133859_ok,t133860_ok,t133861_ok,t133862_ok]
  decide +kernel
def t95535 : CertTree := (.conflictDup 0 3 3 5)
theorem t95535_ok : checkTreeNode 12 85 11 [1,3,10,9,5,0,7,0,0,6,2] [] [] t95535 = true := by
  decide +kernel
def t95534 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95534_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,7,0,0,6,2] [10] [] t95534 = true := by
  decide +kernel
def t95533 : CertTree := (.branch false t133855 [(3,t133856),(5,t133857),(7,t133858)])
theorem t95533_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,0,10,6,2] [] [] t95533 = true := by
  dsimp only [t95533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133855_ok,t133856_ok,t133857_ok,t133858_ok]
  decide +kernel
def t95532 : CertTree := (.branch false t133851 [(3,t133852),(5,t133853),(8,t133854)])
theorem t95532_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,10,0,6,2] [] [] t95532 = true := by
  dsimp only [t95532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133851_ok,t133852_ok,t133853_ok,t133854_ok]
  decide +kernel
def t95531 : CertTree := (.branch false t133847 [(3,t133848),(7,t133849),(8,t133850)])
theorem t95531_ok : checkTreeNode 12 85 11 [1,3,9,0,5,10,7,0,0,6,2] [] [] t95531 = true := by
  dsimp only [t95531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133847_ok,t133848_ok,t133849_ok,t133850_ok]
  decide +kernel
def t95530 : CertTree := (.branch false t133843 [(5,t133844),(7,t133845),(8,t133846)])
theorem t95530_ok : checkTreeNode 12 85 11 [1,3,9,10,5,0,7,0,0,6,2] [] [] t95530 = true := by
  dsimp only [t95530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133843_ok,t133844_ok,t133845_ok,t133846_ok]
  decide +kernel
def t95529 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t95529_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,0,0,6,2] [10] [] t95529 = true := by
  decide +kernel
def t95528 : CertTree := (.branch false t133839 [(2,t133840),(3,t133841),(6,t133842)])
theorem t95528_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,10,9,6,2] [] [] t95528 = true := by
  dsimp only [t95528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133839_ok,t133840_ok,t133841_ok,t133842_ok]
  decide +kernel
def t95527 : CertTree := (.conflictDup 5 7 8 11)
theorem t95527_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,10,0,9,6,2] [] [] t95527 = true := by
  decide +kernel
def t95526 : CertTree := (.conflictDup 3 5 8 10)
theorem t95526_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,0,0,9,6,2] [] [] t95526 = true := by
  decide +kernel
def t95525 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t95525_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,0,0,9,6,2] [] [] t95525 = true := by
  decide +kernel
def t95524 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t95524_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,0,9,6,2] [10] [] t95524 = true := by
  decide +kernel
def t95523 : CertTree := (.branch false t133835 [(2,t133836),(3,t133837),(6,t133838)])
theorem t95523_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,9,10,6,2] [] [] t95523 = true := by
  dsimp only [t95523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133835_ok,t133836_ok,t133837_ok,t133838_ok]
  decide +kernel
def t95522 : CertTree := (.branch false t133831 [(2,t133832),(3,t133833),(8,t133834)])
theorem t95522_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,10,9,0,6,2] [] [] t95522 = true := by
  dsimp only [t95522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133831_ok,t133832_ok,t133833_ok,t133834_ok]
  decide +kernel
def t95521 : CertTree := (.branch false t133827 [(2,t133828),(6,t133829),(8,t133830)])
theorem t95521_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,0,9,0,6,2] [] [] t95521 = true := by
  dsimp only [t95521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133827_ok,t133828_ok,t133829_ok,t133830_ok]
  decide +kernel
def t95520 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t95520_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,0,9,0,6,2] [] [] t95520 = true := by
  decide +kernel
def t95519 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95519_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,9,0,6,2] [10] [] t95519 = true := by
  decide +kernel
def t95518 : CertTree := (.conflictDup 5 7 8 10)
theorem t95518_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,0,10,6,2] [] [] t95518 = true := by
  decide +kernel
def t95517 : CertTree := (.branch false t133823 [(2,t133824),(3,t133825),(8,t133826)])
theorem t95517_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,10,0,6,2] [] [] t95517 = true := by
  dsimp only [t95517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133823_ok,t133824_ok,t133825_ok,t133826_ok]
  decide +kernel
def t95516 : CertTree := (.branch false t133819 [(2,t133820),(7,t133821),(8,t133822)])
theorem t95516_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,9,0,0,6,2] [] [] t95516 = true := by
  dsimp only [t95516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133819_ok,t133820_ok,t133821_ok,t133822_ok]
  decide +kernel
def t95515 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t95515_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,9,0,0,6,2] [] [] t95515 = true := by
  decide +kernel
def t95514 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95514_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,0,0,6,2] [10] [] t95514 = true := by
  decide +kernel
def t95513 : CertTree := (.branch false t133815 [(2,t133816),(6,t133817),(7,t133818)])
theorem t95513_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,0,0,10,6,2] [] [] t95513 = true := by
  dsimp only [t95513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133815_ok,t133816_ok,t133817_ok,t133818_ok]
  decide +kernel
def t95512 : CertTree := (.branch false t133811 [(2,t133812),(6,t133813),(8,t133814)])
theorem t95512_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,0,10,0,6,2] [] [] t95512 = true := by
  dsimp only [t95512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133811_ok,t133812_ok,t133813_ok,t133814_ok]
  decide +kernel
def t95511 : CertTree := (.branch false t133807 [(2,t133808),(7,t133809),(8,t133810)])
theorem t95511_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,10,0,0,6,2] [] [] t95511 = true := by
  dsimp only [t95511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133807_ok,t133808_ok,t133809_ok,t133810_ok]
  decide +kernel
def t95510 : CertTree := (.conflictDup 0 3 3 5)
theorem t95510_ok : checkTreeNode 12 85 11 [1,3,10,9,5,7,0,0,0,6,2] [] [] t95510 = true := by
  decide +kernel
def t95509 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95509_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,0,0,0,6,2] [10] [] t95509 = true := by
  decide +kernel
def t58333 : CertTree := (.branch false t95574 [(2,t95575),(3,t95576),(5,t95577),(6,t95578)])
theorem t58333_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,7,9,6,2] [] [] t58333 = true := by
  dsimp only [t58333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95574_ok,t95575_ok,t95576_ok,t95577_ok,t95578_ok]
  decide +kernel
def t58332 : CertTree := (.branch false t95569 [(2,t95570),(3,t95571),(5,t95572),(8,t95573)])
theorem t58332_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,9,7,0,6,2] [] [] t58332 = true := by
  dsimp only [t58332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95569_ok,t95570_ok,t95571_ok,t95572_ok,t95573_ok]
  decide +kernel
def t58331 : CertTree := (.branch false t95564 [(2,t95565),(3,t95566),(6,t95567),(8,t95568)])
theorem t58331_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,0,7,0,6,2] [] [] t58331 = true := by
  dsimp only [t58331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95564_ok,t95565_ok,t95566_ok,t95567_ok,t95568_ok]
  decide +kernel
def t58330 : CertTree := (.branch false t95559 [(2,t95560),(5,t95561),(6,t95562),(8,t95563)])
theorem t58330_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,0,7,0,6,2] [] [] t58330 = true := by
  dsimp only [t58330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95559_ok,t95560_ok,t95561_ok,t95562_ok,t95563_ok]
  decide +kernel
def t58329 : CertTree := (.branch false t95554 [(3,t95555),(5,t95556),(6,t95557),(8,t95558)])
theorem t58329_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,0,7,0,6,2] [] [] t58329 = true := by
  dsimp only [t58329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95554_ok,t95555_ok,t95556_ok,t95557_ok,t95558_ok]
  decide +kernel
def t58328 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58328_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,7,0,6,2] [9] [] t58328 = true := by
  decide +kernel
def t58327 : CertTree := (.branch false t95549 [(2,t95550),(3,t95551),(5,t95552),(7,t95553)])
theorem t58327_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,0,9,6,2] [] [] t58327 = true := by
  dsimp only [t58327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95549_ok,t95550_ok,t95551_ok,t95552_ok,t95553_ok]
  decide +kernel
def t58326 : CertTree := (.branch false t95544 [(2,t95545),(3,t95546),(5,t95547),(8,t95548)])
theorem t58326_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,9,0,6,2] [] [] t58326 = true := by
  dsimp only [t58326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95544_ok,t95545_ok,t95546_ok,t95547_ok,t95548_ok]
  decide +kernel
def t58325 : CertTree := (.branch false t95539 [(2,t95540),(3,t95541),(7,t95542),(8,t95543)])
theorem t58325_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,7,0,0,6,2] [] [] t58325 = true := by
  dsimp only [t58325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95539_ok,t95540_ok,t95541_ok,t95542_ok,t95543_ok]
  decide +kernel
def t58324 : CertTree := (.branch false t95534 [(2,t95535),(5,t95536),(7,t95537),(8,t95538)])
theorem t58324_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,7,0,0,6,2] [] [] t58324 = true := by
  dsimp only [t58324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95534_ok,t95535_ok,t95536_ok,t95537_ok,t95538_ok]
  decide +kernel
def t58323 : CertTree := (.branch false t95529 [(3,t95530),(5,t95531),(7,t95532),(8,t95533)])
theorem t58323_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,7,0,0,6,2] [] [] t58323 = true := by
  dsimp only [t58323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95529_ok,t95530_ok,t95531_ok,t95532_ok,t95533_ok]
  decide +kernel
def t58322 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t58322_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,0,0,6,2] [9] [] t58322 = true := by
  decide +kernel
def t58321 : CertTree := (.branch false t95524 [(2,t95525),(3,t95526),(6,t95527),(7,t95528)])
theorem t58321_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,0,9,6,2] [] [] t58321 = true := by
  dsimp only [t58321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95524_ok,t95525_ok,t95526_ok,t95527_ok,t95528_ok]
  decide +kernel
def t58320 : CertTree := (.branch false t95519 [(2,t95520),(3,t95521),(6,t95522),(8,t95523)])
theorem t58320_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,9,0,6,2] [] [] t58320 = true := by
  dsimp only [t58320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95519_ok,t95520_ok,t95521_ok,t95522_ok,t95523_ok]
  decide +kernel
def t58319 : CertTree := (.branch false t95514 [(2,t95515),(3,t95516),(7,t95517),(8,t95518)])
theorem t58319_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,9,0,0,6,2] [] [] t58319 = true := by
  dsimp only [t58319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95514_ok,t95515_ok,t95516_ok,t95517_ok,t95518_ok]
  decide +kernel
def t58318 : CertTree := (.branch false t95509 [(2,t95510),(6,t95511),(7,t95512),(8,t95513)])
theorem t58318_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,0,0,0,6,2] [] [] t58318 = true := by
  dsimp only [t58318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95509_ok,t95510_ok,t95511_ok,t95512_ok,t95513_ok]
  decide +kernel
def t58317 : CertTree := (.conflictDup 1 3 4 6)
theorem t58317_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,0,0,0,6,2] [] [] t58317 = true := by
  decide +kernel
def t58316 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t58316_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,0,0,6,2] [9] [] t58316 = true := by
  decide +kernel
def t30991 : CertTree := (.branch false t58328 [(2,t58329),(3,t58330),(5,t58331),(6,t58332),(8,t58333)])
theorem t30991_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,7,0,6,2] [] [] t30991 = true := by
  dsimp only [t30991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58328_ok,t58329_ok,t58330_ok,t58331_ok,t58332_ok,t58333_ok]
  decide +kernel
def t30990 : CertTree := (.branch false t58322 [(2,t58323),(3,t58324),(5,t58325),(7,t58326),(8,t58327)])
theorem t30990_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,0,0,6,2] [] [] t30990 = true := by
  dsimp only [t30990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58322_ok,t58323_ok,t58324_ok,t58325_ok,t58326_ok,t58327_ok]
  decide +kernel
def t30989 : CertTree := (.branch false t58316 [(2,t58317),(3,t58318),(6,t58319),(7,t58320),(8,t58321)])
theorem t30989_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,0,0,6,2] [] [] t30989 = true := by
  dsimp only [t30989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58316_ok,t58317_ok,t58318_ok,t58319_ok,t58320_ok,t58321_ok]
  decide +kernel
def t15524 : CertTree := (.advance 9 11 t30991)
theorem t15524_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,7,0,6,2] [] [] t15524 = true := by
  dsimp only [t15524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30991_ok]
  decide +kernel
def t15523 : CertTree := (.advance 9 11 t30990)
theorem t15523_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,7,0,0,6,2] [] [] t15523 = true := by
  dsimp only [t15523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30990_ok]
  decide +kernel
def t15522 : CertTree := (.advance 9 11 t30989)
theorem t15522_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,0,0,0,6,2] [] [] t15522 = true := by
  dsimp only [t15522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30989_ok]
  decide +kernel
end Pure12L85
