import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210241 : CertTree := (.conflictDup 3 5 8 11)
theorem t210241_ok : checkTreeNode 12 85 17 [1,9,2,16,6,14,5,8,15,3,4] [] [] t210241 = true := by
  decide +kernel
def t210240 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210240_ok : checkTreeNode 12 85 17 [1,9,2,0,6,14,5,8,15,3,4] [16] [] t210240 = true := by
  decide +kernel
def t210239 : CertTree := (.conflictDup 2 4 8 10)
theorem t210239_ok : checkTreeNode 12 85 17 [1,9,2,16,8,5,14,6,15,3,4] [] [] t210239 = true := by
  decide +kernel
def t210238 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210238_ok : checkTreeNode 12 85 17 [1,9,2,0,8,5,14,6,15,3,4] [16] [] t210238 = true := by
  decide +kernel
def t208250 : CertTree := (.branch false t210240 [(3,t210241)])
theorem t208250_ok : checkTreeNode 12 85 16 [1,9,2,0,6,14,5,8,15,3,4] [] [] t208250 = true := by
  dsimp only [t208250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210240_ok,t210241_ok]
  decide +kernel
def t208249 : CertTree := (.conflictDup 0 4 5 8)
theorem t208249_ok : checkTreeNode 12 85 16 [1,9,2,15,6,14,5,8,0,3,4] [] [] t208249 = true := by
  decide +kernel
def t208248 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208248_ok : checkTreeNode 12 85 16 [1,9,2,0,6,14,5,8,0,3,4] [15] [] t208248 = true := by
  decide +kernel
def t208247 : CertTree := (.conflictDup 6 8 8 11)
theorem t208247_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,15,6,14,3,4] [] [] t208247 = true := by
  decide +kernel
def t208246 : CertTree := (.conflictDup 2 4 8 10)
theorem t208246_ok : checkTreeNode 12 85 16 [1,9,2,15,8,5,0,6,14,3,4] [] [] t208246 = true := by
  decide +kernel
def t208245 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208245_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,0,6,14,3,4] [15] [] t208245 = true := by
  decide +kernel
def t208244 : CertTree := (.branch false t210238 [(3,t210239)])
theorem t208244_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,14,6,15,3,4] [] [] t208244 = true := by
  dsimp only [t208244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210238_ok,t210239_ok]
  decide +kernel
def t208243 : CertTree := (.conflictDup 2 5 5 8)
theorem t208243_ok : checkTreeNode 12 85 16 [1,9,2,15,8,5,14,6,0,3,4] [] [] t208243 = true := by
  decide +kernel
def t208242 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208242_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,14,6,0,3,4] [15] [] t208242 = true := by
  decide +kernel
def t201895 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t201895_ok : checkTreeNode 12 85 15 [1,9,2,0,6,0,5,8,14,3,4] [] [] t201895 = true := by
  decide +kernel
def t201894 : CertTree := (.branch false t208248 [(3,t208249),(8,t208250)])
theorem t201894_ok : checkTreeNode 12 85 15 [1,9,2,0,6,14,5,8,0,3,4] [] [] t201894 = true := by
  dsimp only [t201894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208248_ok,t208249_ok,t208250_ok]
  decide +kernel
def t201893 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t201893_ok : checkTreeNode 12 85 15 [1,9,2,14,6,0,5,8,0,3,4] [] [] t201893 = true := by
  decide +kernel
def t201892 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t201892_ok : checkTreeNode 12 85 15 [1,9,2,0,6,0,5,8,0,3,4] [14] [] t201892 = true := by
  decide +kernel
def t201891 : CertTree := (.conflictDup 4 6 8 11)
theorem t201891_ok : checkTreeNode 12 85 15 [1,8,2,0,6,14,5,12,13,3,4] [] [] t201891 = true := by
  decide +kernel
def t201890 : CertTree := (.conflictDup 3 5 8 11)
theorem t201890_ok : checkTreeNode 12 85 15 [1,8,2,14,6,0,5,12,13,3,4] [] [] t201890 = true := by
  decide +kernel
def t201889 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201889_ok : checkTreeNode 12 85 15 [1,8,2,0,6,0,5,12,13,3,4] [14] [] t201889 = true := by
  decide +kernel
def t201888 : CertTree := (.conflictDup 6 8 8 10)
theorem t201888_ok : checkTreeNode 12 85 15 [1,8,2,0,6,13,5,12,14,3,4] [] [] t201888 = true := by
  decide +kernel
def t201887 : CertTree := (.conflictDup 1 5 5 8)
theorem t201887_ok : checkTreeNode 12 85 15 [1,8,2,14,6,13,5,12,0,3,4] [] [] t201887 = true := by
  decide +kernel
def t201886 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201886_ok : checkTreeNode 12 85 15 [1,8,2,0,6,13,5,12,0,3,4] [14] [] t201886 = true := by
  decide +kernel
def t201885 : CertTree := (.branch false t208245 [(3,t208246),(6,t208247)])
theorem t201885_ok : checkTreeNode 12 85 15 [1,9,2,0,8,5,0,6,14,3,4] [] [] t201885 = true := by
  dsimp only [t201885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208245_ok,t208246_ok,t208247_ok]
  decide +kernel
def t201884 : CertTree := (.branch false t208242 [(3,t208243),(8,t208244)])
theorem t201884_ok : checkTreeNode 12 85 15 [1,9,2,0,8,5,14,6,0,3,4] [] [] t201884 = true := by
  dsimp only [t201884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208242_ok,t208243_ok,t208244_ok]
  decide +kernel
def t201883 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t201883_ok : checkTreeNode 12 85 15 [1,9,2,14,8,5,0,6,0,3,4] [] [] t201883 = true := by
  decide +kernel
def t201882 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201882_ok : checkTreeNode 12 85 15 [1,9,2,0,8,5,0,6,0,3,4] [14] [] t201882 = true := by
  decide +kernel
def t201881 : CertTree := (.conflictDup 4 6 8 10)
theorem t201881_ok : checkTreeNode 12 85 15 [1,8,2,0,12,5,13,6,14,3,4] [] [] t201881 = true := by
  decide +kernel
def t201880 : CertTree := (.conflictDup 1 4 5 8)
theorem t201880_ok : checkTreeNode 12 85 15 [1,8,2,14,12,5,13,6,0,3,4] [] [] t201880 = true := by
  decide +kernel
def t201879 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201879_ok : checkTreeNode 12 85 15 [1,8,2,0,12,5,13,6,0,3,4] [14] [] t201879 = true := by
  decide +kernel
def t187402 : CertTree := (.branch false t201892 [(3,t201893),(5,t201894),(8,t201895)])
theorem t187402_ok : checkTreeNode 12 85 14 [1,9,2,0,6,0,5,8,0,3,4] [] [] t187402 = true := by
  dsimp only [t187402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201892_ok,t201893_ok,t201894_ok,t201895_ok]
  decide +kernel
def t187401 : CertTree := (.branch false t201889 [(3,t201890),(5,t201891)])
theorem t187401_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,5,12,13,3,4] [] [] t187401 = true := by
  dsimp only [t187401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201889_ok,t201890_ok,t201891_ok]
  decide +kernel
def t187400 : CertTree := (.branch false t201886 [(3,t201887),(8,t201888)])
theorem t187400_ok : checkTreeNode 12 85 14 [1,8,2,0,6,13,5,12,0,3,4] [] [] t187400 = true := by
  dsimp only [t187400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201886_ok,t201887_ok,t201888_ok]
  decide +kernel
def t187399 : CertTree := (.dual 3 [(1,p 0x2d291e318a)] [])
theorem t187399_ok : checkTreeNode 12 85 14 [1,8,2,13,6,0,5,12,0,3,4] [] [] t187399 = true := by
  decide +kernel
def t187398 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187398_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,5,12,0,3,4] [13] [] t187398 = true := by
  decide +kernel
def t187397 : CertTree := (.branch false t201882 [(3,t201883),(6,t201884),(8,t201885)])
theorem t187397_ok : checkTreeNode 12 85 14 [1,9,2,0,8,5,0,6,0,3,4] [] [] t187397 = true := by
  dsimp only [t187397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201882_ok,t201883_ok,t201884_ok,t201885_ok]
  decide +kernel
def t187396 : CertTree := (.dual 3 [(1,p 0x111ce6122106)] [])
theorem t187396_ok : checkTreeNode 12 85 14 [1,8,2,0,12,5,0,6,13,3,4] [] [] t187396 = true := by
  decide +kernel
def t187395 : CertTree := (.branch false t201879 [(3,t201880),(8,t201881)])
theorem t187395_ok : checkTreeNode 12 85 14 [1,8,2,0,12,5,13,6,0,3,4] [] [] t187395 = true := by
  dsimp only [t187395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201879_ok,t201880_ok,t201881_ok]
  decide +kernel
def t187394 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t187394_ok : checkTreeNode 12 85 14 [1,8,2,13,12,5,0,6,0,3,4] [] [] t187394 = true := by
  decide +kernel
def t187393 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187393_ok : checkTreeNode 12 85 14 [1,8,2,0,12,5,0,6,0,3,4] [13] [] t187393 = true := by
  decide +kernel
def t159805 : CertTree := (.advance 6 8 t187402)
theorem t159805_ok : checkTreeNode 12 85 13 [1,9,2,0,6,0,5,8,0,3,4] [] [] t159805 = true := by
  dsimp only [t159805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187402_ok]
  decide +kernel
def t159804 : CertTree := (.dual 3 [(1,p 0x890838f18c5162106)] [])
theorem t159804_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,5,0,12,3,4] [] [] t159804 = true := by
  decide +kernel
def t159803 : CertTree := (.branch false t187398 [(3,t187399),(5,t187400),(8,t187401)])
theorem t159803_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,5,12,0,3,4] [] [] t159803 = true := by
  dsimp only [t159803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187398_ok,t187399_ok,t187400_ok,t187401_ok]
  decide +kernel
def t159802 : CertTree := (.dual 9999 [(833,p 0x1744841c58a41842082102),(2500,p 0x5d12107122106)] [])
theorem t159802_ok : checkTreeNode 12 85 13 [1,8,2,0,6,12,5,0,0,3,4] [] [] t159802 = true := by
  decide +kernel
def t159801 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t159801_ok : checkTreeNode 12 85 13 [1,8,2,12,6,0,5,0,0,3,4] [] [] t159801 = true := by
  decide +kernel
def t159800 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159800_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,5,0,0,3,4] [12] [] t159800 = true := by
  decide +kernel
def t159799 : CertTree := (.advance 4 6 t187397)
theorem t159799_ok : checkTreeNode 12 85 13 [1,9,2,0,8,5,0,6,0,3,4] [] [] t159799 = true := by
  dsimp only [t159799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187397_ok]
  decide +kernel
def t159798 : CertTree := (.dual 10000 [(1667,p 0x111ce61a48841842082102),(1666,p 0x4473986922106)] [])
theorem t159798_ok : checkTreeNode 12 85 13 [1,8,2,0,0,5,0,6,12,3,4] [] [] t159798 = true := by
  decide +kernel
def t159797 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t159797_ok : checkTreeNode 12 85 13 [1,8,2,0,0,5,12,6,0,3,4] [] [] t159797 = true := by
  decide +kernel
def t159796 : CertTree := (.branch false t187393 [(3,t187394),(6,t187395),(8,t187396)])
theorem t159796_ok : checkTreeNode 12 85 13 [1,8,2,0,12,5,0,6,0,3,4] [] [] t159796 = true := by
  dsimp only [t159796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187393_ok,t187394_ok,t187395_ok,t187396_ok]
  decide +kernel
def t159795 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61a2948),(3333,p 0x739c294a)] [])
theorem t159795_ok : checkTreeNode 12 85 13 [1,8,2,12,0,5,0,6,0,3,4] [] [] t159795 = true := by
  decide +kernel
def t159794 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t159794_ok : checkTreeNode 12 85 13 [1,8,2,0,0,5,0,6,0,3,4] [12] [] t159794 = true := by
  decide +kernel
def t121128 : CertTree := (.advance 0 3 t159805)
theorem t121128_ok : checkTreeNode 12 85 12 [1,9,2,0,6,0,5,8,0,3,4] [] [] t121128 = true := by
  dsimp only [t121128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159805_ok]
  decide +kernel
def t121127 : CertTree := (.branch false t159800 [(3,t159801),(5,t159802),(7,t159803),(8,t159804)])
theorem t121127_ok : checkTreeNode 12 85 12 [1,8,2,0,6,0,5,0,0,3,4] [] [] t121127 = true := by
  dsimp only [t121127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159800_ok,t159801_ok,t159802_ok,t159803_ok,t159804_ok]
  decide +kernel
def t121126 : CertTree := (.advance 0 3 t159799)
theorem t121126_ok : checkTreeNode 12 85 12 [1,9,2,0,8,5,0,6,0,3,4] [] [] t121126 = true := by
  dsimp only [t121126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159799_ok]
  decide +kernel
def t121125 : CertTree := (.branch false t159794 [(3,t159795),(4,t159796),(6,t159797),(8,t159798)])
theorem t121125_ok : checkTreeNode 12 85 12 [1,8,2,0,0,5,0,6,0,3,4] [] [] t121125 = true := by
  dsimp only [t121125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159794_ok,t159795_ok,t159796_ok,t159797_ok,t159798_ok]
  decide +kernel
def t83858 : CertTree := (.conflictDup 4 6 8 11)
theorem t83858_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,5,6,10,3,4] [] [] t83858 = true := by
  decide +kernel
def t83857 : CertTree := (.conflictDup 3 5 5 8)
theorem t83857_ok : checkTreeNode 12 85 11 [1,0,2,10,9,8,5,6,0,3,4] [] [] t83857 = true := by
  decide +kernel
def t83856 : CertTree := (.conflictDup 0 2 6 8)
theorem t83856_ok : checkTreeNode 12 85 11 [1,10,2,0,9,8,5,6,0,3,4] [] [] t83856 = true := by
  decide +kernel
def t83855 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83855_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,5,6,0,3,4] [10] [] t83855 = true := by
  decide +kernel
def t83854 : CertTree := (.conflictDup 4 6 8 11)
theorem t83854_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,5,6,10,3,4] [] [] t83854 = true := by
  decide +kernel
def t83853 : CertTree := (.conflictDup 2 5 5 8)
theorem t83853_ok : checkTreeNode 12 85 11 [1,0,2,10,8,9,5,6,0,3,4] [] [] t83853 = true := by
  decide +kernel
def t83852 : CertTree := (.conflictDup 0 2 6 8)
theorem t83852_ok : checkTreeNode 12 85 11 [1,10,2,0,8,9,5,6,0,3,4] [] [] t83852 = true := by
  decide +kernel
def t83851 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83851_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,5,6,0,3,4] [10] [] t83851 = true := by
  decide +kernel
def t83850 : CertTree := (.conflictDup 6 8 8 10)
theorem t83850_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,5,8,10,3,4] [] [] t83850 = true := by
  decide +kernel
def t83849 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83849_ok : checkTreeNode 12 85 11 [1,0,2,10,6,9,5,8,0,3,4] [] [] t83849 = true := by
  decide +kernel
def t83848 : CertTree := (.conflictDup 0 3 6 8)
theorem t83848_ok : checkTreeNode 12 85 11 [1,10,2,0,6,9,5,8,0,3,4] [] [] t83848 = true := by
  decide +kernel
def t83847 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83847_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,5,8,0,3,4] [10] [] t83847 = true := by
  decide +kernel
def t83846 : CertTree := (.advance 1 3 t121128)
theorem t83846_ok : checkTreeNode 12 85 11 [1,9,2,0,6,0,5,8,0,3,4] [] [] t83846 = true := by
  dsimp only [t83846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121128_ok]
  decide +kernel
def t83845 : CertTree := (.advance 0 3 t121127)
theorem t83845_ok : checkTreeNode 12 85 11 [1,8,2,0,6,0,5,0,0,3,4] [] [] t83845 = true := by
  dsimp only [t83845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121127_ok]
  decide +kernel
def t83844 : CertTree := (.conflictDup 5 7 8 10)
theorem t83844_ok : checkTreeNode 12 85 11 [1,0,2,9,0,5,8,6,10,3,4] [] [] t83844 = true := by
  decide +kernel
def t83843 : CertTree := (.conflictDup 3 5 5 8)
theorem t83843_ok : checkTreeNode 12 85 11 [1,0,2,9,10,5,8,6,0,3,4] [] [] t83843 = true := by
  decide +kernel
def t83842 : CertTree := (.conflictDup 0 3 5 7)
theorem t83842_ok : checkTreeNode 12 85 11 [1,10,2,9,0,5,8,6,0,3,4] [] [] t83842 = true := by
  decide +kernel
def t83841 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t83841_ok : checkTreeNode 12 85 11 [1,0,2,9,0,5,8,6,0,3,4] [10] [] t83841 = true := by
  decide +kernel
def t83840 : CertTree := (.conflictDup 4 6 8 10)
theorem t83840_ok : checkTreeNode 12 85 11 [1,0,2,0,8,5,9,6,10,3,4] [] [] t83840 = true := by
  decide +kernel
def t83839 : CertTree := (.conflictDup 2 5 5 8)
theorem t83839_ok : checkTreeNode 12 85 11 [1,0,2,10,8,5,9,6,0,3,4] [] [] t83839 = true := by
  decide +kernel
def t83838 : CertTree := (.conflictDup 0 3 4 6)
theorem t83838_ok : checkTreeNode 12 85 11 [1,10,2,0,8,5,9,6,0,3,4] [] [] t83838 = true := by
  decide +kernel
def t83837 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83837_ok : checkTreeNode 12 85 11 [1,0,2,0,8,5,9,6,0,3,4] [10] [] t83837 = true := by
  decide +kernel
def t83836 : CertTree := (.advance 1 3 t121126)
theorem t83836_ok : checkTreeNode 12 85 11 [1,9,2,0,8,5,0,6,0,3,4] [] [] t83836 = true := by
  dsimp only [t83836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121126_ok]
  decide +kernel
def t83835 : CertTree := (.advance 0 3 t121125)
theorem t83835_ok : checkTreeNode 12 85 11 [1,8,2,0,0,5,0,6,0,3,4] [] [] t83835 = true := by
  dsimp only [t83835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121125_ok]
  decide +kernel
def t83834 : CertTree := (.conflictDup 6 8 8 11)
theorem t83834_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,9,8,10,3,4] [] [] t83834 = true := by
  decide +kernel
def t83833 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83833_ok : checkTreeNode 12 85 11 [1,0,2,10,6,5,9,8,0,3,4] [] [] t83833 = true := by
  decide +kernel
def t83832 : CertTree := (.conflictDup 0 2 4 6)
theorem t83832_ok : checkTreeNode 12 85 11 [1,10,2,0,6,5,9,8,0,3,4] [] [] t83832 = true := by
  decide +kernel
def t83831 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83831_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,9,8,0,3,4] [10] [] t83831 = true := by
  decide +kernel
def t83830 : CertTree := (.conflictDup 6 8 8 11)
theorem t83830_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,8,9,10,3,4] [] [] t83830 = true := by
  decide +kernel
def t83829 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83829_ok : checkTreeNode 12 85 11 [1,0,2,10,6,5,8,9,0,3,4] [] [] t83829 = true := by
  decide +kernel
def t83828 : CertTree := (.conflictDup 0 3 5 7)
theorem t83828_ok : checkTreeNode 12 85 11 [1,10,2,0,6,5,8,9,0,3,4] [] [] t83828 = true := by
  decide +kernel
def t83827 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83827_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,8,9,0,3,4] [10] [] t83827 = true := by
  decide +kernel
def t47850 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47850_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,5,6,9,3,4] [] [] t47850 = true := by
  decide +kernel
def t47849 : CertTree := (.branch false t83855 [(1,t83856),(3,t83857),(8,t83858)])
theorem t47849_ok : checkTreeNode 12 85 10 [1,0,2,0,9,8,5,6,0,3,4] [] [] t47849 = true := by
  dsimp only [t47849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83855_ok,t83856_ok,t83857_ok,t83858_ok]
  decide +kernel
def t47848 : CertTree := (.conflictDup 2 4 6 8)
theorem t47848_ok : checkTreeNode 12 85 10 [1,0,2,9,0,8,5,6,0,3,4] [] [] t47848 = true := by
  decide +kernel
def t47847 : CertTree := (.conflictDup 1 3 6 8)
theorem t47847_ok : checkTreeNode 12 85 10 [1,9,2,0,0,8,5,6,0,3,4] [] [] t47847 = true := by
  decide +kernel
def t47846 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t47846_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,5,6,0,3,4] [9] [] t47846 = true := by
  decide +kernel
def t47845 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47845_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,5,6,9,3,4] [] [] t47845 = true := by
  decide +kernel
def t47844 : CertTree := (.branch false t83851 [(1,t83852),(3,t83853),(8,t83854)])
theorem t47844_ok : checkTreeNode 12 85 10 [1,0,2,0,8,9,5,6,0,3,4] [] [] t47844 = true := by
  dsimp only [t47844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83851_ok,t83852_ok,t83853_ok,t83854_ok]
  decide +kernel
def t47843 : CertTree := (.conflictDup 2 4 6 8)
theorem t47843_ok : checkTreeNode 12 85 10 [1,0,2,9,8,0,5,6,0,3,4] [] [] t47843 = true := by
  decide +kernel
def t47842 : CertTree := (.conflictDup 1 3 6 8)
theorem t47842_ok : checkTreeNode 12 85 10 [1,9,2,0,8,0,5,6,0,3,4] [] [] t47842 = true := by
  decide +kernel
def t47841 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47841_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,5,6,0,3,4] [9] [] t47841 = true := by
  decide +kernel
def t47840 : CertTree := (.dual 10000 [(333,p 0x2e5a0e29061e39481ca3122082),(667,p 0x2e520e21061e39481ca3122082),(1000,p 0x421014a50e1882)] [])
theorem t47840_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,5,0,9,3,4] [] [] t47840 = true := by
  decide +kernel
def t47839 : CertTree := (.dual 5000 [(326,p 0x5cb4a05a4e29262239481ca3162882),(326,p 0xb92940d14a4122082),(109,p 0x4a5214a50e1882)] [])
theorem t47839_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,5,9,0,3,4] [] [] t47839 = true := by
  decide +kernel
def t47838 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t47838_ok : checkTreeNode 12 85 10 [1,0,2,8,9,6,5,0,0,3,4] [] [] t47838 = true := by
  decide +kernel
def t47837 : CertTree := (.conflictDup 1 3 5 7)
theorem t47837_ok : checkTreeNode 12 85 10 [1,9,2,8,0,6,5,0,0,3,4] [] [] t47837 = true := by
  decide +kernel
def t47836 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t47836_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,5,0,0,3,4] [9] [] t47836 = true := by
  decide +kernel
def t47835 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47835_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,5,8,9,3,4] [] [] t47835 = true := by
  decide +kernel
def t47834 : CertTree := (.branch false t83847 [(1,t83848),(3,t83849),(8,t83850)])
theorem t47834_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,5,8,0,3,4] [] [] t47834 = true := by
  dsimp only [t47834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83847_ok,t83848_ok,t83849_ok,t83850_ok]
  decide +kernel
def t47833 : CertTree := (.dual 10000 [(117,p 0x5cb4a05a4e4c831439881cc3162882),(430,p 0x5cb4a05a4e4c8314398818c3162882),(117,p 0x5cb4a05a4e448314398818c3162882),(78,p 0x172d281693911cc5122082),(860,p 0x16948f18c50e1882),(195,p 0x4a521cc60e1882)] [])
theorem t47833_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,5,8,0,3,4] [] [] t47833 = true := by
  decide +kernel
def t47832 : CertTree := (.advance 0 2 t83846)
theorem t47832_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,5,8,0,3,4] [] [] t47832 = true := by
  dsimp only [t47832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83846_ok]
  decide +kernel
def t47831 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47831_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,5,8,0,3,4] [9] [] t47831 = true := by
  decide +kernel
def t47830 : CertTree := (.dual 5000 [(223,p 0x2e5a0e2d0614828f1c83162882),(45,p 0x990838b10830e1882),(714,p 0x890838b10830e1882),(45,p 0x22420e10840e1882)] [])
theorem t47830_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,5,0,9,3,4] [] [] t47830 = true := by
  decide +kernel
def t47829 : CertTree := (.conflictDup 4 6 6 8)
theorem t47829_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,5,9,0,3,4] [] [] t47829 = true := by
  decide +kernel
def t47828 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t47828_ok : checkTreeNode 12 85 10 [1,0,2,9,6,8,5,0,0,3,4] [] [] t47828 = true := by
  decide +kernel
def t47827 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t47827_ok : checkTreeNode 12 85 10 [1,9,2,0,6,8,5,0,0,3,4] [] [] t47827 = true := by
  decide +kernel
def t47826 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47826_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,5,0,0,3,4] [9] [] t47826 = true := by
  decide +kernel
def t47825 : CertTree := (.advance 1 3 t83845)
theorem t47825_ok : checkTreeNode 12 85 10 [1,8,2,0,6,0,5,0,0,3,4] [] [] t47825 = true := by
  dsimp only [t47825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83845_ok]
  decide +kernel
def t47824 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47824_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,8,6,9,3,4] [] [] t47824 = true := by
  decide +kernel
def t47823 : CertTree := (.conflictDup 4 6 6 8)
theorem t47823_ok : checkTreeNode 12 85 10 [1,0,2,0,9,5,8,6,0,3,4] [] [] t47823 = true := by
  decide +kernel
def t47822 : CertTree := (.branch false t83841 [(1,t83842),(4,t83843),(8,t83844)])
theorem t47822_ok : checkTreeNode 12 85 10 [1,0,2,9,0,5,8,6,0,3,4] [] [] t47822 = true := by
  dsimp only [t47822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83841_ok,t83842_ok,t83843_ok,t83844_ok]
  decide +kernel
def t47821 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t47821_ok : checkTreeNode 12 85 10 [1,9,2,0,0,5,8,6,0,3,4] [] [] t47821 = true := by
  decide +kernel
def t47820 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t47820_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,8,6,0,3,4] [9] [] t47820 = true := by
  decide +kernel
def t47819 : CertTree := (.dual 10001 [(217,p 0x1120e60e728d1883122082),(1522,p 0x1120e60e728b14830e1882),(218,p 0x111ce60e728b14830e1882),(434,p 0xe738b10830e1882)] [])
theorem t47819_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,0,6,9,3,4] [] [] t47819 = true := by
  decide +kernel
def t47818 : CertTree := (.branch false t83837 [(1,t83838),(3,t83839),(8,t83840)])
theorem t47818_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,9,6,0,3,4] [] [] t47818 = true := by
  dsimp only [t47818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83837_ok,t83838_ok,t83839_ok,t83840_ok]
  decide +kernel
def t47817 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47817_ok : checkTreeNode 12 85 10 [1,0,2,9,8,5,0,6,0,3,4] [] [] t47817 = true := by
  decide +kernel
def t47816 : CertTree := (.advance 0 2 t83836)
theorem t47816_ok : checkTreeNode 12 85 10 [1,9,2,0,8,5,0,6,0,3,4] [] [] t47816 = true := by
  dsimp only [t47816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83836_ok]
  decide +kernel
def t47815 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47815_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,0,6,0,3,4] [9] [] t47815 = true := by
  decide +kernel
def t47814 : CertTree := (.advance 1 3 t83835)
theorem t47814_ok : checkTreeNode 12 85 10 [1,8,2,0,0,5,0,6,0,3,4] [] [] t47814 = true := by
  dsimp only [t47814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83835_ok]
  decide +kernel
def t47813 : CertTree := (.dual 10000 [(333,p 0x2e5a0e29061e39481ca3122082),(667,p 0x2e520e21061e39481ca3122082),(1000,p 0x421014a50e1882)] [])
theorem t47813_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,6,0,9,3,4] [] [] t47813 = true := by
  decide +kernel
def t47812 : CertTree := (.dual 5000 [(326,p 0x5cb4a05a4e29262239481ca3162882),(326,p 0xb92940d14a4122082),(109,p 0x4a5214a50e1882)] [])
theorem t47812_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,6,9,0,3,4] [] [] t47812 = true := by
  decide +kernel
def t47811 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t47811_ok : checkTreeNode 12 85 10 [1,0,2,8,9,5,6,0,0,3,4] [] [] t47811 = true := by
  decide +kernel
def t47810 : CertTree := (.conflictDup 1 3 5 7)
theorem t47810_ok : checkTreeNode 12 85 10 [1,9,2,8,0,5,6,0,0,3,4] [] [] t47810 = true := by
  decide +kernel
def t47809 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t47809_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,6,0,0,3,4] [9] [] t47809 = true := by
  decide +kernel
def t47808 : CertTree := (.dual 10001 [(217,p 0x1120e60e728d1883122082),(1522,p 0x1120e60e728b14830e1882),(218,p 0x111ce60e728b14830e1882),(434,p 0xe738b10830e1882)] [])
theorem t47808_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,0,8,9,3,4] [] [] t47808 = true := by
  decide +kernel
def t47807 : CertTree := (.branch false t83831 [(1,t83832),(3,t83833),(8,t83834)])
theorem t47807_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,9,8,0,3,4] [] [] t47807 = true := by
  dsimp only [t47807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83831_ok,t83832_ok,t83833_ok,t83834_ok]
  decide +kernel
def t47806 : CertTree := (.conflictDup 2 4 4 6)
theorem t47806_ok : checkTreeNode 12 85 10 [1,0,2,9,6,5,0,8,0,3,4] [] [] t47806 = true := by
  decide +kernel
def t47805 : CertTree := (.conflictDup 1 3 4 6)
theorem t47805_ok : checkTreeNode 12 85 10 [1,9,2,0,6,5,0,8,0,3,4] [] [] t47805 = true := by
  decide +kernel
def t47804 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47804_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,0,8,0,3,4] [9] [] t47804 = true := by
  decide +kernel
def t47803 : CertTree := (.dual 10006 [(556,p 0x2e5a0e2d0614828f1c831a3082),(277,p 0x990838910830e1882),(834,p 0x10840910830e1882)] [])
theorem t47803_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,8,0,9,3,4] [] [] t47803 = true := by
  decide +kernel
def t47802 : CertTree := (.branch false t83827 [(1,t83828),(3,t83829),(8,t83830)])
theorem t47802_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,8,9,0,3,4] [] [] t47802 = true := by
  dsimp only [t47802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83827_ok,t83828_ok,t83829_ok,t83830_ok]
  decide +kernel
def t47801 : CertTree := (.conflictDup 2 4 4 6)
theorem t47801_ok : checkTreeNode 12 85 10 [1,0,2,9,6,5,8,0,0,3,4] [] [] t47801 = true := by
  decide +kernel
def t47800 : CertTree := (.conflictDup 1 3 4 6)
theorem t47800_ok : checkTreeNode 12 85 10 [1,9,2,0,6,5,8,0,0,3,4] [] [] t47800 = true := by
  decide +kernel
def t47799 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47799_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,8,0,0,3,4] [9] [] t47799 = true := by
  decide +kernel
def t24439 : CertTree := (.conflictDup 6 8 8 11)
theorem t24439_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,8,6,3,4] [] [] t24439 = true := by
  decide +kernel
def t24438 : CertTree := (.conflictDup 5 7 8 11)
theorem t24438_ok : checkTreeNode 12 85 9 [1,0,2,0,0,8,5,0,6,3,4] [] [] t24438 = true := by
  decide +kernel
def t24437 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t24437_ok : checkTreeNode 12 85 9 [1,0,2,0,8,0,5,0,6,3,4] [] [] t24437 = true := by
  decide +kernel
def t24436 : CertTree := (.dual 9998 [(227,p 0x5cb41c99e39481ca3162882),(909,p 0x5c941c89e314814a3122082),(682,p 0x22420e3cd14a40e1882)] [])
theorem t24436_ok : checkTreeNode 12 85 9 [1,0,2,8,0,0,5,0,6,3,4] [] [] t24436 = true := by
  decide +kernel
def t24435 : CertTree := (.conflictDup 0 2 8 10)
theorem t24435_ok : checkTreeNode 12 85 9 [1,8,2,0,0,0,5,0,6,3,4] [] [] t24435 = true := by
  decide +kernel
def t24434 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t24434_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,0,6,3,4] [8] [] t24434 = true := by
  decide +kernel
def t24433 : CertTree := (.conflictDup 6 8 8 10)
theorem t24433_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,6,8,3,4] [] [] t24433 = true := by
  decide +kernel
def t24432 : CertTree := (.branch false t47846 [(1,t47847),(3,t47848),(4,t47849),(8,t47850)])
theorem t24432_ok : checkTreeNode 12 85 9 [1,0,2,0,0,8,5,6,0,3,4] [] [] t24432 = true := by
  dsimp only [t24432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47846_ok,t47847_ok,t47848_ok,t47849_ok,t47850_ok]
  decide +kernel
def t24431 : CertTree := (.branch false t47841 [(1,t47842),(3,t47843),(5,t47844),(8,t47845)])
theorem t24431_ok : checkTreeNode 12 85 9 [1,0,2,0,8,0,5,6,0,3,4] [] [] t24431 = true := by
  dsimp only [t24431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47841_ok,t47842_ok,t47843_ok,t47844_ok,t47845_ok]
  decide +kernel
def t24430 : CertTree := (.dual 10002 [(556,p 0xb96940b49c9a2394818a3162882),(555,p 0xb96940a49c89e314814a3122082),(556,p 0xf14a50e1882)] [])
theorem t24430_ok : checkTreeNode 12 85 9 [1,0,2,8,0,0,5,6,0,3,4] [] [] t24430 = true := by
  decide +kernel
def t24429 : CertTree := (.conflictDup 0 3 6 8)
theorem t24429_ok : checkTreeNode 12 85 9 [1,8,2,0,0,0,5,6,0,3,4] [] [] t24429 = true := by
  decide +kernel
def t24428 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t24428_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,5,6,0,3,4] [8] [] t24428 = true := by
  decide +kernel
def t24427 : CertTree := (.conflictDup 5 7 8 10)
theorem t24427_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,5,0,8,3,4] [] [] t24427 = true := by
  decide +kernel
def t24426 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t24426_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,5,8,0,3,4] [] [] t24426 = true := by
  decide +kernel
def t24425 : CertTree := (.dual 10006 [(179,p 0xbae5a0e2d0614829120831e3882),(357,p 0xbae5a0e290610828f1c83162882),(178,p 0x5d1210710830910830e1882),(893,p 0x2e890838910830e1882),(179,p 0x2a890838910830e1882)] [])
theorem t24425_ok : checkTreeNode 12 85 9 [1,0,2,0,8,6,5,0,0,3,4] [] [] t24425 = true := by
  decide +kernel
def t24424 : CertTree := (.branch false t47836 [(1,t47837),(4,t47838),(7,t47839),(8,t47840)])
theorem t24424_ok : checkTreeNode 12 85 9 [1,0,2,8,0,6,5,0,0,3,4] [] [] t24424 = true := by
  dsimp only [t24424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47836_ok,t47837_ok,t47838_ok,t47839_ok,t47840_ok]
  decide +kernel
def t24423 : CertTree := (.conflictDup 0 3 5 7)
theorem t24423_ok : checkTreeNode 12 85 9 [1,8,2,0,0,6,5,0,0,3,4] [] [] t24423 = true := by
  decide +kernel
def t24422 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t24422_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,5,0,0,3,4] [8] [] t24422 = true := by
  decide +kernel
def t24421 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24421_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,5,0,8,3,4] [] [] t24421 = true := by
  decide +kernel
def t24420 : CertTree := (.branch false t47831 [(1,t47832),(3,t47833),(5,t47834),(8,t47835)])
theorem t24420_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,5,8,0,3,4] [] [] t24420 = true := by
  dsimp only [t24420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47831_ok,t47832_ok,t47833_ok,t47834_ok,t47835_ok]
  decide +kernel
def t24419 : CertTree := (.branch false t47826 [(1,t47827),(3,t47828),(7,t47829),(8,t47830)])
theorem t24419_ok : checkTreeNode 12 85 9 [1,0,2,0,6,8,5,0,0,3,4] [] [] t24419 = true := by
  dsimp only [t24419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47826_ok,t47827_ok,t47828_ok,t47829_ok,t47830_ok]
  decide +kernel
def t24418 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t24418_ok : checkTreeNode 12 85 9 [1,0,2,8,6,0,5,0,0,3,4] [] [] t24418 = true := by
  decide +kernel
def t24417 : CertTree := (.advance 0 2 t47825)
theorem t24417_ok : checkTreeNode 12 85 9 [1,8,2,0,6,0,5,0,0,3,4] [] [] t24417 = true := by
  dsimp only [t24417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47825_ok]
  decide +kernel
def t24416 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t24416_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,5,0,0,3,4] [8] [] t24416 = true := by
  decide +kernel
def t24415 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t24415_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,0,6,8,3,4] [] [] t24415 = true := by
  decide +kernel
def t24414 : CertTree := (.branch false t47820 [(1,t47821),(3,t47822),(4,t47823),(8,t47824)])
theorem t24414_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,8,6,0,3,4] [] [] t24414 = true := by
  dsimp only [t24414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47820_ok,t47821_ok,t47822_ok,t47823_ok,t47824_ok]
  decide +kernel
def t24413 : CertTree := (.branch false t47815 [(1,t47816),(3,t47817),(6,t47818),(8,t47819)])
theorem t24413_ok : checkTreeNode 12 85 9 [1,0,2,0,8,5,0,6,0,3,4] [] [] t24413 = true := by
  dsimp only [t24413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47815_ok,t47816_ok,t47817_ok,t47818_ok,t47819_ok]
  decide +kernel
def t24412 : CertTree := (.dual 10003 [(469,p 0xb96941320e61e314818a3122082),(625,p 0xb96941320e61e314814a3122082),(469,p 0xb94941120e61e314814a3122082),(156,p 0x2239cc14a50e1882)] [])
theorem t24412_ok : checkTreeNode 12 85 9 [1,0,2,8,0,5,0,6,0,3,4] [] [] t24412 = true := by
  decide +kernel
def t24411 : CertTree := (.advance 0 2 t47814)
theorem t24411_ok : checkTreeNode 12 85 9 [1,8,2,0,0,5,0,6,0,3,4] [] [] t24411 = true := by
  dsimp only [t24411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47814_ok]
  decide +kernel
def t24410 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t24410_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,0,6,0,3,4] [8] [] t24410 = true := by
  decide +kernel
def t24409 : CertTree := (.conflictDup 5 7 8 10)
theorem t24409_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,6,0,8,3,4] [] [] t24409 = true := by
  decide +kernel
def t24408 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t24408_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,6,8,0,3,4] [] [] t24408 = true := by
  decide +kernel
def t24407 : CertTree := (.dual 10006 [(179,p 0xbae5a0e2d0614829120831e3882),(357,p 0xbae5a0e290610828f1c83162882),(178,p 0x5d1210710830910830e1882),(893,p 0x2e890838910830e1882),(179,p 0x2a890838910830e1882)] [])
theorem t24407_ok : checkTreeNode 12 85 9 [1,0,2,0,8,5,6,0,0,3,4] [] [] t24407 = true := by
  decide +kernel
def t24406 : CertTree := (.branch false t47809 [(1,t47810),(4,t47811),(7,t47812),(8,t47813)])
theorem t24406_ok : checkTreeNode 12 85 9 [1,0,2,8,0,5,6,0,0,3,4] [] [] t24406 = true := by
  dsimp only [t24406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47809_ok,t47810_ok,t47811_ok,t47812_ok,t47813_ok]
  decide +kernel
def t24405 : CertTree := (.conflictDup 0 3 5 7)
theorem t24405_ok : checkTreeNode 12 85 9 [1,8,2,0,0,5,6,0,0,3,4] [] [] t24405 = true := by
  decide +kernel
def t24404 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t24404_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,6,0,0,3,4] [8] [] t24404 = true := by
  decide +kernel
def t24403 : CertTree := (.conflictDup 4 6 8 10)
theorem t24403_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,0,8,3,4] [] [] t24403 = true := by
  decide +kernel
def t24402 : CertTree := (.branch false t47804 [(1,t47805),(3,t47806),(6,t47807),(8,t47808)])
theorem t24402_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,8,0,3,4] [] [] t24402 = true := by
  dsimp only [t24402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47804_ok,t47805_ok,t47806_ok,t47807_ok,t47808_ok]
  decide +kernel
def t24401 : CertTree := (.branch false t47799 [(1,t47800),(3,t47801),(7,t47802),(8,t47803)])
theorem t24401_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,8,0,0,3,4] [] [] t24401 = true := by
  dsimp only [t24401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47799_ok,t47800_ok,t47801_ok,t47802_ok,t47803_ok]
  decide +kernel
def t24400 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t24400_ok : checkTreeNode 12 85 9 [1,0,2,8,6,5,0,0,0,3,4] [] [] t24400 = true := by
  decide +kernel
def t24399 : CertTree := (.conflictDup 0 3 4 6)
theorem t24399_ok : checkTreeNode 12 85 9 [1,8,2,0,6,5,0,0,0,3,4] [] [] t24399 = true := by
  decide +kernel
def t24398 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t24398_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,0,0,3,4] [8] [] t24398 = true := by
  decide +kernel
def t11676 : CertTree := (.branch false t24434 [(1,t24435),(3,t24436),(4,t24437),(5,t24438),(7,t24439)])
theorem t11676_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,5,0,6,3,4] [] [] t11676 = true := by
  dsimp only [t11676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24434_ok,t24435_ok,t24436_ok,t24437_ok,t24438_ok,t24439_ok]
  decide +kernel
def t11675 : CertTree := (.branch false t24428 [(1,t24429),(3,t24430),(4,t24431),(5,t24432),(8,t24433)])
theorem t11675_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,5,6,0,3,4] [] [] t11675 = true := by
  dsimp only [t11675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24428_ok,t24429_ok,t24430_ok,t24431_ok,t24432_ok,t24433_ok]
  decide +kernel
def t11674 : CertTree := (.branch false t24422 [(1,t24423),(3,t24424),(4,t24425),(7,t24426),(8,t24427)])
theorem t11674_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,5,0,0,3,4] [] [] t11674 = true := by
  dsimp only [t11674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24422_ok,t24423_ok,t24424_ok,t24425_ok,t24426_ok,t24427_ok]
  decide +kernel
def t11673 : CertTree := (.branch false t24416 [(1,t24417),(3,t24418),(5,t24419),(7,t24420),(8,t24421)])
theorem t11673_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,5,0,0,3,4] [] [] t11673 = true := by
  dsimp only [t11673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24416_ok,t24417_ok,t24418_ok,t24419_ok,t24420_ok,t24421_ok]
  decide +kernel
def t11672 : CertTree := (.branch false t24410 [(1,t24411),(3,t24412),(4,t24413),(6,t24414),(8,t24415)])
theorem t11672_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,6,0,3,4] [] [] t11672 = true := by
  dsimp only [t11672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24410_ok,t24411_ok,t24412_ok,t24413_ok,t24414_ok,t24415_ok]
  decide +kernel
def t11671 : CertTree := (.branch false t24404 [(1,t24405),(3,t24406),(4,t24407),(7,t24408),(8,t24409)])
theorem t11671_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,6,0,0,3,4] [] [] t11671 = true := by
  dsimp only [t11671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24404_ok,t24405_ok,t24406_ok,t24407_ok,t24408_ok,t24409_ok]
  decide +kernel
def t11670 : CertTree := (.branch false t24398 [(1,t24399),(3,t24400),(6,t24401),(7,t24402),(8,t24403)])
theorem t11670_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,0,0,3,4] [] [] t11670 = true := by
  dsimp only [t11670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24398_ok,t24399_ok,t24400_ok,t24401_ok,t24402_ok,t24403_ok]
  decide +kernel
def t4764 : CertTree := (.advance 9 11 t11676)
theorem t4764_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,0,6,3,4] [] [] t4764 = true := by
  dsimp only [t4764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11676_ok]
  decide +kernel
def t4763 : CertTree := (.advance 9 11 t11675)
theorem t4763_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,6,0,3,4] [] [] t4763 = true := by
  dsimp only [t4763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11675_ok]
  decide +kernel
def t4762 : CertTree := (.advance 9 11 t11674)
theorem t4762_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,5,0,0,3,4] [] [] t4762 = true := by
  dsimp only [t4762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11674_ok]
  decide +kernel
def t4761 : CertTree := (.advance 9 11 t11673)
theorem t4761_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,5,0,0,3,4] [] [] t4761 = true := by
  dsimp only [t4761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11673_ok]
  decide +kernel
def t4760 : CertTree := (.dual 10000 [(263,p 0x175cb41c89e39481ca3162882),(921,p 0x175c941c89e314814a3122082),(395,p 0x1744841c89a294814a3122082),(526,p 0x318c)] [])
theorem t4760_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,5,0,0,3,4] [] [] t4760 = true := by
  decide +kernel
def t4759 : CertTree := (.conflictDup 0 2 9 11)
theorem t4759_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,5,0,0,3,4] [] [] t4759 = true := by
  decide +kernel
def t4758 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t4758_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,5,0,0,3,4] [6] [] t4758 = true := by
  decide +kernel
def t4757 : CertTree := (.dual 9998 [(227,p 0xbae59cc44f1c83162882),(455,p 0xbaa41cc3cd1883122082),(454,p 0xaa239cc3cb14830e1882),(682,p 0x99e39cc34910830e1882),(227,p 0x89e39cc34910830e1882)] [])
theorem t4757_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,0,6,3,4] [] [] t4757 = true := by
  decide +kernel
def t4756 : CertTree := (.advance 9 11 t11672)
theorem t4756_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,6,0,3,4] [] [] t4756 = true := by
  dsimp only [t4756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11672_ok]
  decide +kernel
def t4755 : CertTree := (.advance 9 11 t11671)
theorem t4755_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,6,0,0,3,4] [] [] t4755 = true := by
  dsimp only [t4755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11671_ok]
  decide +kernel
def t4754 : CertTree := (.advance 9 11 t11670)
theorem t4754_ok : checkTreeNode 12 85 7 [1,0,2,0,6,5,0,0,0,3,4] [] [] t4754 = true := by
  dsimp only [t4754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11670_ok]
  decide +kernel
def t4753 : CertTree := (.dual 10002 [(333,p 0x175d320e61e314818a3122082),(834,p 0x175d320e61e314814a3122082),(333,p 0x174d120e61e314814a3122082),(167,p 0x1745120e61a294814a3122082)] [])
theorem t4753_ok : checkTreeNode 12 85 7 [1,0,2,6,0,5,0,0,0,3,4] [] [] t4753 = true := by
  decide +kernel
def t4752 : CertTree := (.conflictDup 0 2 9 11)
theorem t4752_ok : checkTreeNode 12 85 7 [1,6,2,0,0,5,0,0,0,3,4] [] [] t4752 = true := by
  decide +kernel
def t4751 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4751_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,0,0,3,4] [6] [] t4751 = true := by
  decide +kernel
def t1683 : CertTree := (.branch false t4758 [(1,t4759),(3,t4760),(4,t4761),(5,t4762),(7,t4763),(8,t4764)])
theorem t1683_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,0,0,3,4] [] [] t1683 = true := by
  dsimp only [t1683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4758_ok,t4759_ok,t4760_ok,t4761_ok,t4762_ok,t4763_ok,t4764_ok]
  decide +kernel
def t1682 : CertTree := (.branch false t4751 [(1,t4752),(3,t4753),(4,t4754),(6,t4755),(7,t4756),(8,t4757)])
theorem t1682_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,0,0,3,4] [] [] t1682 = true := by
  dsimp only [t1682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4751_ok,t4752_ok,t4753_ok,t4754_ok,t4755_ok,t4756_ok,t4757_ok]
  decide +kernel
end Pure12L85
