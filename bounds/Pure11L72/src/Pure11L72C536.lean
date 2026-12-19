import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230149 : CertTree := (.conflictDup 1 3 7 9)
theorem t230149_ok : checkTreeNode 11 72 18 [2,1,17,9,4,7,5,10,8,6] [] [] t230149 = true := by
  decide +kernel
def t230148 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230148_ok : checkTreeNode 11 72 18 [2,1,0,9,4,7,5,10,8,6] [17] [] t230148 = true := by
  decide +kernel
def t229386 : CertTree := (.branch false t230148 [(2,t230149)])
theorem t229386_ok : checkTreeNode 11 72 17 [2,1,0,9,4,7,5,10,8,6] [] [] t229386 = true := by
  dsimp only [t229386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230148_ok,t230149_ok]
  decide +kernel
def t229385 : CertTree := (.conflictDup 1 4 7 10)
theorem t229385_ok : checkTreeNode 11 72 17 [2,1,8,16,4,10,5,12,6,7] [] [] t229385 = true := by
  decide +kernel
def t229384 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229384_ok : checkTreeNode 11 72 17 [2,1,8,0,4,10,5,12,6,7] [16] [] t229384 = true := by
  decide +kernel
def t229383 : CertTree := (.conflictDup 1 4 6 10)
theorem t229383_ok : checkTreeNode 11 72 17 [2,1,9,16,4,13,5,6,8,7] [] [] t229383 = true := by
  decide +kernel
def t229382 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229382_ok : checkTreeNode 11 72 17 [2,1,9,0,4,13,5,6,8,7] [16] [] t229382 = true := by
  decide +kernel
def t227466 : CertTree := (.advance 4 7 t229386)
theorem t227466_ok : checkTreeNode 11 72 16 [2,1,0,9,4,7,5,10,8,6] [] [] t227466 = true := by
  dsimp only [t227466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229386_ok]
  decide +kernel
def t227465 : CertTree := (.branch false t229384 [(3,t229385)])
theorem t227465_ok : checkTreeNode 11 72 16 [2,1,8,0,4,10,5,12,6,7] [] [] t227465 = true := by
  dsimp only [t227465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229384_ok,t229385_ok]
  decide +kernel
def t227464 : CertTree := (.branch false t229382 [(3,t229383)])
theorem t227464_ok : checkTreeNode 11 72 16 [2,1,9,0,4,13,5,6,8,7] [] [] t227464 = true := by
  dsimp only [t227464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229382_ok,t229383_ok]
  decide +kernel
def t223878 : CertTree := (.advance 6 8 t227466)
theorem t223878_ok : checkTreeNode 11 72 15 [2,1,0,9,4,7,5,10,8,6] [] [] t223878 = true := by
  dsimp only [t223878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227466_ok]
  decide +kernel
def t223877 : CertTree := (.advance 5 7 t227465)
theorem t223877_ok : checkTreeNode 11 72 15 [2,1,8,0,4,10,5,12,6,7] [] [] t223877 = true := by
  dsimp only [t223877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227465_ok]
  decide +kernel
def t223876 : CertTree := (.advance 8 10 t227464)
theorem t223876_ok : checkTreeNode 11 72 15 [2,1,9,0,4,13,5,6,8,7] [] [] t223876 = true := by
  dsimp only [t223876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227464_ok]
  decide +kernel
def t215350 : CertTree := (.conflictDup 4 6 7 9)
theorem t215350_ok : checkTreeNode 11 72 14 [2,1,8,0,4,13,5,7,10,6] [] [] t215350 = true := by
  decide +kernel
def t215349 : CertTree := (.conflictDup 3 5 7 9)
theorem t215349_ok : checkTreeNode 11 72 14 [2,1,8,13,4,0,5,7,10,6] [] [] t215349 = true := by
  decide +kernel
def t215348 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215348_ok : checkTreeNode 11 72 14 [2,1,8,0,4,0,5,7,10,6] [13] [] t215348 = true := by
  decide +kernel
def t215347 : CertTree := (.advance 8 10 t223878)
theorem t215347_ok : checkTreeNode 11 72 14 [2,1,0,9,4,7,5,10,8,6] [] [] t215347 = true := by
  dsimp only [t215347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223878_ok]
  decide +kernel
def t215346 : CertTree := (.conflictDup 0 5 7 10)
theorem t215346_ok : checkTreeNode 11 72 14 [2,1,7,13,4,11,5,9,12,6] [] [] t215346 = true := by
  decide +kernel
def t215345 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215345_ok : checkTreeNode 11 72 14 [2,1,7,0,4,11,5,9,12,6] [13] [] t215345 = true := by
  decide +kernel
def t215344 : CertTree := (.advance 4 6 t223877)
theorem t215344_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,5,12,6,7] [] [] t215344 = true := by
  dsimp only [t215344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223877_ok]
  decide +kernel
def t215343 : CertTree := (.advance 7 9 t223876)
theorem t215343_ok : checkTreeNode 11 72 14 [2,1,9,0,4,13,5,6,8,7] [] [] t215343 = true := by
  dsimp only [t215343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223876_ok]
  decide +kernel
def t215342 : CertTree := (.conflictDup 2 5 6 10)
theorem t215342_ok : checkTreeNode 11 72 14 [2,1,9,13,4,0,5,6,8,7] [] [] t215342 = true := by
  decide +kernel
def t215341 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215341_ok : checkTreeNode 11 72 14 [2,1,9,0,4,0,5,6,8,7] [13] [] t215341 = true := by
  decide +kernel
def t197859 : CertTree := (.conflictDup 5 7 7 9)
theorem t197859_ok : checkTreeNode 11 72 13 [2,1,8,0,4,12,5,10,7,6] [] [] t197859 = true := by
  decide +kernel
def t197858 : CertTree := (.conflictDup 0 4 7 10)
theorem t197858_ok : checkTreeNode 11 72 13 [2,1,8,12,4,0,5,10,7,6] [] [] t197858 = true := by
  decide +kernel
def t197857 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197857_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,5,10,7,6] [12] [] t197857 = true := by
  decide +kernel
def t197856 : CertTree := (.conflictDup 4 7 7 9)
theorem t197856_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,5,12,7,6] [] [] t197856 = true := by
  decide +kernel
def t197855 : CertTree := (.dual 10000 [(1111,p 0x2a4a0e),(4445,p 0x4210)] [])
theorem t197855_ok : checkTreeNode 11 72 13 [2,1,8,12,4,10,5,0,7,6] [] [] t197855 = true := by
  decide +kernel
def t197854 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197854_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,5,0,7,6] [12] [] t197854 = true := by
  decide +kernel
def t197853 : CertTree := (.branch false t215348 [(3,t215349),(5,t215350)])
theorem t197853_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,5,7,10,6] [] [] t197853 = true := by
  dsimp only [t197853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215348_ok,t215349_ok,t215350_ok]
  decide +kernel
def t197852 : CertTree := (.advance 3 5 t215347)
theorem t197852_ok : checkTreeNode 11 72 13 [2,1,0,9,4,7,5,10,8,6] [] [] t197852 = true := by
  dsimp only [t197852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215347_ok]
  decide +kernel
def t197851 : CertTree := (.conflictDup 4 6 6 8)
theorem t197851_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,5,11,9,6] [] [] t197851 = true := by
  decide +kernel
def t197850 : CertTree := (.conflictDup 0 5 7 10)
theorem t197850_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,5,11,9,6] [] [] t197850 = true := by
  decide +kernel
def t197849 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197849_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,5,11,9,6] [12] [] t197849 = true := by
  decide +kernel
def t197848 : CertTree := (.conflictDup 5 7 8 10)
theorem t197848_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,5,9,11,6] [] [] t197848 = true := by
  decide +kernel
def t197847 : CertTree := (.conflictDup 0 5 7 10)
theorem t197847_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,5,9,11,6] [] [] t197847 = true := by
  decide +kernel
def t197846 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197846_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,5,9,11,6] [12] [] t197846 = true := by
  decide +kernel
def t197845 : CertTree := (.branch false t215345 [(3,t215346)])
theorem t197845_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,5,9,12,6] [] [] t197845 = true := by
  dsimp only [t197845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215345_ok,t215346_ok]
  decide +kernel
def t197844 : CertTree := (.conflictDup 3 5 5 7)
theorem t197844_ok : checkTreeNode 11 72 13 [2,1,7,12,4,11,5,9,0,6] [] [] t197844 = true := by
  decide +kernel
def t197843 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197843_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,5,9,0,6] [12] [] t197843 = true := by
  decide +kernel
def t197842 : CertTree := (.conflictDup 4 6 7 9)
theorem t197842_ok : checkTreeNode 11 72 13 [2,1,8,0,4,12,5,10,6,7] [] [] t197842 = true := by
  decide +kernel
def t197841 : CertTree := (.conflictDup 0 4 7 10)
theorem t197841_ok : checkTreeNode 11 72 13 [2,1,8,12,4,0,5,10,6,7] [] [] t197841 = true := by
  decide +kernel
def t197840 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197840_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,5,10,6,7] [12] [] t197840 = true := by
  decide +kernel
def t197839 : CertTree := (.advance 8 10 t215344)
theorem t197839_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,5,12,6,7] [] [] t197839 = true := by
  dsimp only [t197839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215344_ok]
  decide +kernel
def t197838 : CertTree := (.dual 10000 [(1111,p 0x2a4a0e),(4445,p 0x4210)] [])
theorem t197838_ok : checkTreeNode 11 72 13 [2,1,8,12,4,10,5,0,6,7] [] [] t197838 = true := by
  decide +kernel
def t197837 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197837_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,5,0,6,7] [12] [] t197837 = true := by
  decide +kernel
def t197836 : CertTree := (.branch false t215341 [(3,t215342),(5,t215343)])
theorem t197836_ok : checkTreeNode 11 72 13 [2,1,9,0,4,0,5,6,8,7] [] [] t197836 = true := by
  dsimp only [t197836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215341_ok,t215342_ok,t215343_ok]
  decide +kernel
def t169822 : CertTree := (.branch false t197857 [(3,t197858),(5,t197859)])
theorem t169822_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,5,10,7,6] [] [] t169822 = true := by
  dsimp only [t169822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197857_ok,t197858_ok,t197859_ok]
  decide +kernel
def t169821 : CertTree := (.branch false t197854 [(3,t197855),(7,t197856)])
theorem t169821_ok : checkTreeNode 11 72 12 [2,1,8,0,4,10,5,0,7,6] [] [] t169821 = true := by
  dsimp only [t169821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197854_ok,t197855_ok,t197856_ok]
  decide +kernel
def t169820 : CertTree := (.advance 6 8 t197853)
theorem t169820_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,5,7,10,6] [] [] t169820 = true := by
  dsimp only [t169820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197853_ok]
  decide +kernel
def t169819 : CertTree := (.advance 5 7 t197852)
theorem t169819_ok : checkTreeNode 11 72 12 [2,1,0,9,4,7,5,10,8,6] [] [] t169819 = true := by
  dsimp only [t169819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197852_ok]
  decide +kernel
def t169818 : CertTree := (.branch false t197849 [(3,t197850),(5,t197851)])
theorem t169818_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,5,11,9,6] [] [] t169818 = true := by
  dsimp only [t169818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197849_ok,t197850_ok,t197851_ok]
  decide +kernel
def t169817 : CertTree := (.conflictDup 4 6 8 10)
theorem t169817_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,5,0,9,6] [] [] t169817 = true := by
  decide +kernel
def t169816 : CertTree := (.conflictDup 3 5 8 10)
theorem t169816_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,5,0,9,6] [] [] t169816 = true := by
  decide +kernel
def t169815 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169815_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,5,0,9,6] [11] [] t169815 = true := by
  decide +kernel
def t169814 : CertTree := (.branch false t197846 [(3,t197847),(5,t197848)])
theorem t169814_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,5,9,11,6] [] [] t169814 = true := by
  dsimp only [t169814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197846_ok,t197847_ok,t197848_ok]
  decide +kernel
def t169813 : CertTree := (.branch false t197843 [(3,t197844),(8,t197845)])
theorem t169813_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,5,9,0,6] [] [] t169813 = true := by
  dsimp only [t169813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197843_ok,t197844_ok,t197845_ok]
  decide +kernel
def t169812 : CertTree := (.dual 10000 [(1429,p 0x1529281e398a),(1428,p 0x1525281e318a)] [])
theorem t169812_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,5,9,0,6] [] [] t169812 = true := by
  decide +kernel
def t169811 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t169811_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,5,9,0,6] [11] [] t169811 = true := by
  decide +kernel
def t169810 : CertTree := (.branch false t197840 [(3,t197841),(5,t197842)])
theorem t169810_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,5,10,6,7] [] [] t169810 = true := by
  dsimp only [t169810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197840_ok,t197841_ok,t197842_ok]
  decide +kernel
def t169809 : CertTree := (.branch false t197837 [(3,t197838),(7,t197839)])
theorem t169809_ok : checkTreeNode 11 72 12 [2,1,8,0,4,10,5,0,6,7] [] [] t169809 = true := by
  dsimp only [t169809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197837_ok,t197838_ok,t197839_ok]
  decide +kernel
def t169808 : CertTree := (.advance 0 3 t197836)
theorem t169808_ok : checkTreeNode 11 72 12 [2,1,9,0,4,0,5,6,8,7] [] [] t169808 = true := by
  dsimp only [t169808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197836_ok]
  decide +kernel
def t133290 : CertTree := (.conflictDup 3 6 7 10)
theorem t133290_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,5,9,7,6] [] [] t133290 = true := by
  decide +kernel
def t133289 : CertTree := (.conflictDup 0 3 8 10)
theorem t133289_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,5,9,7,6] [] [] t133289 = true := by
  decide +kernel
def t133288 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133288_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,5,9,7,6] [10] [] t133288 = true := by
  decide +kernel
def t133287 : CertTree := (.advance 0 3 t169822)
theorem t133287_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,5,10,7,6] [] [] t133287 = true := by
  dsimp only [t133287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169822_ok]
  decide +kernel
def t133286 : CertTree := (.advance 0 3 t169821)
theorem t133286_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,5,0,7,6] [] [] t133286 = true := by
  dsimp only [t133286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169821_ok]
  decide +kernel
def t133285 : CertTree := (.dual 16 [(1,p 0x2a520e3c73143188),(2,p 0x1525071e398a),(3,p 0x318c)] [])
theorem t133285_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,5,0,7,6] [] [] t133285 = true := by
  decide +kernel
def t133284 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t133284_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,5,0,7,6] [10] [] t133284 = true := by
  decide +kernel
def t133283 : CertTree := (.conflictDup 4 6 8 10)
theorem t133283_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,5,7,8,6] [] [] t133283 = true := by
  decide +kernel
def t133282 : CertTree := (.conflictDup 0 5 6 10)
theorem t133282_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,5,7,8,6] [] [] t133282 = true := by
  decide +kernel
def t133281 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133281_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,5,7,8,6] [10] [] t133281 = true := by
  decide +kernel
def t133280 : CertTree := (.advance 0 3 t169820)
theorem t133280_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,5,7,10,6] [] [] t133280 = true := by
  dsimp only [t133280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169820_ok]
  decide +kernel
def t133279 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t133279_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,5,7,0,6] [] [] t133279 = true := by
  decide +kernel
def t133278 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t133278_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,5,7,0,6] [] [] t133278 = true := by
  decide +kernel
def t133277 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t133277_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,5,7,0,6] [10] [] t133277 = true := by
  decide +kernel
def t133276 : CertTree := (.advance 4 6 t169819)
theorem t133276_ok : checkTreeNode 11 72 11 [2,1,0,9,4,7,5,10,8,6] [] [] t133276 = true := by
  dsimp only [t133276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169819_ok]
  decide +kernel
def t133275 : CertTree := (.conflictDup 1 3 4 6)
theorem t133275_ok : checkTreeNode 11 72 11 [2,1,10,9,4,7,5,0,8,6] [] [] t133275 = true := by
  decide +kernel
def t133274 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133274_ok : checkTreeNode 11 72 11 [2,1,0,9,4,7,5,0,8,6] [10] [] t133274 = true := by
  decide +kernel
def t133273 : CertTree := (.conflictDup 5 7 8 10)
theorem t133273_ok : checkTreeNode 11 72 11 [2,1,0,7,4,10,5,8,9,6] [] [] t133273 = true := by
  decide +kernel
def t133272 : CertTree := (.conflictDup 2 4 7 9)
theorem t133272_ok : checkTreeNode 11 72 11 [2,1,10,7,4,0,5,8,9,6] [] [] t133272 = true := by
  decide +kernel
def t133271 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133271_ok : checkTreeNode 11 72 11 [2,1,0,7,4,0,5,8,9,6] [10] [] t133271 = true := by
  decide +kernel
def t133270 : CertTree := (.conflictDup 6 8 8 10)
theorem t133270_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,5,10,9,6] [] [] t133270 = true := by
  decide +kernel
def t133269 : CertTree := (.conflictDup 0 3 5 7)
theorem t133269_ok : checkTreeNode 11 72 11 [2,1,10,7,4,8,5,0,9,6] [] [] t133269 = true := by
  decide +kernel
def t133268 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133268_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,5,0,9,6] [10] [] t133268 = true := by
  decide +kernel
def t133267 : CertTree := (.branch false t169815 [(3,t169816),(5,t169817),(7,t169818)])
theorem t133267_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,5,0,9,6] [] [] t133267 = true := by
  dsimp only [t133267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169815_ok,t169816_ok,t169817_ok,t169818_ok]
  decide +kernel
def t133266 : CertTree := (.branch false t169811 [(3,t169812),(5,t169813),(8,t169814)])
theorem t133266_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,5,9,0,6] [] [] t133266 = true := by
  dsimp only [t133266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169811_ok,t169812_ok,t169813_ok,t169814_ok]
  decide +kernel
def t133265 : CertTree := (.conflictDup 3 6 7 10)
theorem t133265_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,5,9,6,7] [] [] t133265 = true := by
  decide +kernel
def t133264 : CertTree := (.conflictDup 0 3 8 10)
theorem t133264_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,5,9,6,7] [] [] t133264 = true := by
  decide +kernel
def t133263 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133263_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,5,9,6,7] [10] [] t133263 = true := by
  decide +kernel
def t133262 : CertTree := (.advance 0 3 t169810)
theorem t133262_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,5,10,6,7] [] [] t133262 = true := by
  dsimp only [t133262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169810_ok]
  decide +kernel
def t133261 : CertTree := (.advance 0 3 t169809)
theorem t133261_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,5,0,6,7] [] [] t133261 = true := by
  dsimp only [t133261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169809_ok]
  decide +kernel
def t133260 : CertTree := (.dual 16 [(1,p 0x2a520e3c73143188),(2,p 0x1525071e398a),(3,p 0x318c)] [])
theorem t133260_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,5,0,6,7] [] [] t133260 = true := by
  decide +kernel
def t133259 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t133259_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,5,0,6,7] [10] [] t133259 = true := by
  decide +kernel
def t133258 : CertTree := (.conflictDup 4 7 7 9)
theorem t133258_ok : checkTreeNode 11 72 11 [2,1,0,9,4,7,5,10,6,8] [] [] t133258 = true := by
  decide +kernel
def t133257 : CertTree := (.conflictDup 1 3 4 6)
theorem t133257_ok : checkTreeNode 11 72 11 [2,1,10,9,4,7,5,0,6,8] [] [] t133257 = true := by
  decide +kernel
def t133256 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133256_ok : checkTreeNode 11 72 11 [2,1,0,9,4,7,5,0,6,8] [10] [] t133256 = true := by
  decide +kernel
def t133255 : CertTree := (.conflictDup 5 7 8 10)
theorem t133255_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,5,6,8,7] [] [] t133255 = true := by
  decide +kernel
def t133254 : CertTree := (.conflictDup 0 5 6 10)
theorem t133254_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,5,6,8,7] [] [] t133254 = true := by
  decide +kernel
def t133253 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133253_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,5,6,8,7] [10] [] t133253 = true := by
  decide +kernel
def t133252 : CertTree := (.advance 6 8 t169808)
theorem t133252_ok : checkTreeNode 11 72 11 [2,1,9,0,4,0,5,6,8,7] [] [] t133252 = true := by
  dsimp only [t133252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169808_ok]
  decide +kernel
def t93602 : CertTree := (.branch false t133288 [(2,t133289),(5,t133290)])
theorem t93602_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,5,9,7,6] [] [] t93602 = true := by
  dsimp only [t93602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133288_ok,t133289_ok,t133290_ok]
  decide +kernel
def t93601 : CertTree := (.conflictDup 4 6 8 10)
theorem t93601_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,5,0,7,6] [] [] t93601 = true := by
  decide +kernel
def t93600 : CertTree := (.conflictDup 0 3 3 5)
theorem t93600_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,5,0,7,6] [] [] t93600 = true := by
  decide +kernel
def t93599 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93599_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,5,0,7,6] [9] [] t93599 = true := by
  decide +kernel
def t93598 : CertTree := (.branch false t133284 [(3,t133285),(5,t133286),(7,t133287)])
theorem t93598_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,5,0,7,6] [] [] t93598 = true := by
  dsimp only [t93598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133284_ok,t133285_ok,t133286_ok,t133287_ok]
  decide +kernel
def t93597 : CertTree := (.conflictDup 5 7 8 10)
theorem t93597_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,5,7,8,6] [] [] t93597 = true := by
  decide +kernel
def t93596 : CertTree := (.branch false t133281 [(2,t133282),(5,t133283)])
theorem t93596_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,5,7,8,6] [] [] t93596 = true := by
  dsimp only [t93596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133281_ok,t133282_ok,t133283_ok]
  decide +kernel
def t93595 : CertTree := (.conflictDup 0 3 6 8)
theorem t93595_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,5,7,8,6] [] [] t93595 = true := by
  decide +kernel
def t93594 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93594_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,5,7,8,6] [9] [] t93594 = true := by
  decide +kernel
def t93593 : CertTree := (.branch false t133277 [(3,t133278),(5,t133279),(8,t133280)])
theorem t93593_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,5,7,0,6] [] [] t93593 = true := by
  dsimp only [t93593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133277_ok,t133278_ok,t133279_ok,t133280_ok]
  decide +kernel
def t93592 : CertTree := (.conflictDup 6 8 8 10)
theorem t93592_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,5,9,8,6] [] [] t93592 = true := by
  decide +kernel
def t93591 : CertTree := (.branch false t133274 [(2,t133275),(7,t133276)])
theorem t93591_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,5,0,8,6] [] [] t93591 = true := by
  dsimp only [t93591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133274_ok,t133275_ok,t133276_ok]
  decide +kernel
def t93590 : CertTree := (.conflictDup 0 3 5 7)
theorem t93590_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,5,0,8,6] [] [] t93590 = true := by
  decide +kernel
def t93589 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t93589_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,5,0,8,6] [9] [] t93589 = true := by
  decide +kernel
def t93588 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t93588_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,5,8,9,6] [] [] t93588 = true := by
  decide +kernel
def t93587 : CertTree := (.conflictDup 3 5 6 8)
theorem t93587_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,5,8,0,6] [] [] t93587 = true := by
  decide +kernel
def t93586 : CertTree := (.conflictDup 0 3 5 7)
theorem t93586_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,5,8,0,6] [] [] t93586 = true := by
  decide +kernel
def t93585 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93585_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,5,8,0,6] [9] [] t93585 = true := by
  decide +kernel
def t93584 : CertTree := (.conflictDup 6 8 8 10)
theorem t93584_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,5,9,8,6] [] [] t93584 = true := by
  decide +kernel
def t93583 : CertTree := (.conflictDup 5 7 8 10)
theorem t93583_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,5,0,8,6] [] [] t93583 = true := by
  decide +kernel
def t93582 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t93582_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,5,0,8,6] [] [] t93582 = true := by
  decide +kernel
def t93581 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93581_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,5,0,8,6] [9] [] t93581 = true := by
  decide +kernel
def t93580 : CertTree := (.branch false t133271 [(2,t133272),(5,t133273)])
theorem t93580_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,5,8,9,6] [] [] t93580 = true := by
  dsimp only [t93580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133271_ok,t133272_ok,t133273_ok]
  decide +kernel
def t93579 : CertTree := (.conflictDup 4 6 6 8)
theorem t93579_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,5,8,0,6] [] [] t93579 = true := by
  decide +kernel
def t93578 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t93578_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,5,8,0,6] [] [] t93578 = true := by
  decide +kernel
def t93577 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93577_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,5,8,0,6] [9] [] t93577 = true := by
  decide +kernel
def t93576 : CertTree := (.branch false t133268 [(2,t133269),(7,t133270)])
theorem t93576_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,5,0,9,6] [] [] t93576 = true := by
  dsimp only [t93576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133268_ok,t133269_ok,t133270_ok]
  decide +kernel
def t93575 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t93575_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,5,9,0,6] [] [] t93575 = true := by
  decide +kernel
def t93574 : CertTree := (.conflictDup 1 4 4 7)
theorem t93574_ok : checkTreeNode 11 72 10 [2,1,9,7,4,8,5,0,0,6] [] [] t93574 = true := by
  decide +kernel
def t93573 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93573_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,5,0,0,6] [9] [] t93573 = true := by
  decide +kernel
def t93572 : CertTree := (.advance 0 3 t133267)
theorem t93572_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,5,0,9,6] [] [] t93572 = true := by
  dsimp only [t93572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133267_ok]
  decide +kernel
def t93571 : CertTree := (.advance 0 3 t133266)
theorem t93571_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,5,9,0,6] [] [] t93571 = true := by
  dsimp only [t93571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133266_ok]
  decide +kernel
def t93570 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t93570_ok : checkTreeNode 11 72 10 [2,1,7,0,4,9,5,0,0,6] [] [] t93570 = true := by
  decide +kernel
def t93569 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t93569_ok : checkTreeNode 11 72 10 [2,1,7,9,4,0,5,0,0,6] [] [] t93569 = true := by
  decide +kernel
def t93568 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t93568_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,5,0,0,6] [9] [] t93568 = true := by
  decide +kernel
def t93567 : CertTree := (.branch false t133263 [(2,t133264),(5,t133265)])
theorem t93567_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,5,9,6,7] [] [] t93567 = true := by
  dsimp only [t93567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133263_ok,t133264_ok,t133265_ok]
  decide +kernel
def t93566 : CertTree := (.conflictDup 4 6 8 10)
theorem t93566_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,5,0,6,7] [] [] t93566 = true := by
  decide +kernel
def t93565 : CertTree := (.conflictDup 0 3 3 5)
theorem t93565_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,5,0,6,7] [] [] t93565 = true := by
  decide +kernel
def t93564 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93564_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,5,0,6,7] [9] [] t93564 = true := by
  decide +kernel
def t93563 : CertTree := (.branch false t133259 [(3,t133260),(5,t133261),(7,t133262)])
theorem t93563_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,5,0,6,7] [] [] t93563 = true := by
  dsimp only [t93563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133259_ok,t133260_ok,t133261_ok,t133262_ok]
  decide +kernel
def t93562 : CertTree := (.conflictDup 5 7 8 10)
theorem t93562_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,5,7,6,8] [] [] t93562 = true := by
  decide +kernel
def t93561 : CertTree := (.conflictDup 3 5 7 9)
theorem t93561_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,5,7,6,8] [] [] t93561 = true := by
  decide +kernel
def t93560 : CertTree := (.conflictDup 0 3 6 8)
theorem t93560_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,5,7,6,8] [] [] t93560 = true := by
  decide +kernel
def t93559 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93559_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,5,7,6,8] [9] [] t93559 = true := by
  decide +kernel
def t93558 : CertTree := (.conflictDup 6 8 8 10)
theorem t93558_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,5,9,6,8] [] [] t93558 = true := by
  decide +kernel
def t93557 : CertTree := (.branch false t133256 [(2,t133257),(7,t133258)])
theorem t93557_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,5,0,6,8] [] [] t93557 = true := by
  dsimp only [t93557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133256_ok,t133257_ok,t133258_ok]
  decide +kernel
def t93556 : CertTree := (.conflictDup 0 3 5 7)
theorem t93556_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,5,0,6,8] [] [] t93556 = true := by
  decide +kernel
def t93555 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t93555_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,5,0,6,8] [9] [] t93555 = true := by
  decide +kernel
def t93554 : CertTree := (.conflictDup 5 7 7 9)
theorem t93554_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,5,6,8,7] [] [] t93554 = true := by
  decide +kernel
def t93553 : CertTree := (.branch false t133253 [(2,t133254),(5,t133255)])
theorem t93553_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,5,6,8,7] [] [] t93553 = true := by
  dsimp only [t93553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133253_ok,t133254_ok,t133255_ok]
  decide +kernel
def t93552 : CertTree := (.advance 1 3 t133252)
theorem t93552_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,5,6,8,7] [] [] t93552 = true := by
  dsimp only [t93552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133252_ok]
  decide +kernel
def t93551 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93551_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,5,6,8,7] [9] [] t93551 = true := by
  decide +kernel
def t93550 : CertTree := (.conflictDup 4 6 7 9)
theorem t93550_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,5,6,7,8] [] [] t93550 = true := by
  decide +kernel
def t93549 : CertTree := (.conflictDup 3 5 7 9)
theorem t93549_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,5,6,7,8] [] [] t93549 = true := by
  decide +kernel
def t93548 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t93548_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,5,6,7,8] [] [] t93548 = true := by
  decide +kernel
def t93547 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93547_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,5,6,7,8] [9] [] t93547 = true := by
  decide +kernel
def t56750 : CertTree := (.conflictDup 6 8 8 10)
theorem t56750_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,8,7,6] [] [] t56750 = true := by
  decide +kernel
def t56749 : CertTree := (.conflictDup 5 7 8 10)
theorem t56749_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,5,0,7,6] [] [] t56749 = true := by
  decide +kernel
def t56748 : CertTree := (.branch false t93599 [(2,t93600),(5,t93601),(7,t93602)])
theorem t56748_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,5,0,7,6] [] [] t56748 = true := by
  dsimp only [t56748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93599_ok,t93600_ok,t93601_ok,t93602_ok]
  decide +kernel
def t56747 : CertTree := (.advance 1 3 t93598)
theorem t56747_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,5,0,7,6] [] [] t56747 = true := by
  dsimp only [t56747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93598_ok]
  decide +kernel
def t56746 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t56746_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,0,7,6] [8] [] t56746 = true := by
  decide +kernel
def t56745 : CertTree := (.branch false t93594 [(2,t93595),(3,t93596),(5,t93597)])
theorem t56745_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,7,8,6] [] [] t56745 = true := by
  dsimp only [t56745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93594_ok,t93595_ok,t93596_ok,t93597_ok]
  decide +kernel
def t56744 : CertTree := (.conflictDup 4 6 6 8)
theorem t56744_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,5,7,0,6] [] [] t56744 = true := by
  decide +kernel
def t56743 : CertTree := (.conflictDup 3 5 6 8)
theorem t56743_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,5,7,0,6] [] [] t56743 = true := by
  decide +kernel
def t56742 : CertTree := (.advance 1 3 t93593)
theorem t56742_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,5,7,0,6] [] [] t56742 = true := by
  dsimp only [t56742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93593_ok]
  decide +kernel
def t56741 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t56741_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,7,0,6] [8] [] t56741 = true := by
  decide +kernel
def t56740 : CertTree := (.branch false t93589 [(2,t93590),(3,t93591),(7,t93592)])
theorem t56740_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,5,0,8,6] [] [] t56740 = true := by
  dsimp only [t56740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93589_ok,t93590_ok,t93591_ok,t93592_ok]
  decide +kernel
def t56739 : CertTree := (.branch false t93585 [(2,t93586),(3,t93587),(8,t93588)])
theorem t56739_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,5,8,0,6] [] [] t56739 = true := by
  dsimp only [t56739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93585_ok,t93586_ok,t93587_ok,t93588_ok]
  decide +kernel
def t56738 : CertTree := (.conflictDup 3 5 5 7)
theorem t56738_ok : checkTreeNode 11 72 9 [2,1,0,8,4,7,5,0,0,6] [] [] t56738 = true := by
  decide +kernel
def t56737 : CertTree := (.conflictDup 0 3 4 6)
theorem t56737_ok : checkTreeNode 11 72 9 [2,1,8,0,4,7,5,0,0,6] [] [] t56737 = true := by
  decide +kernel
def t56736 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t56736_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,5,0,0,6] [8] [] t56736 = true := by
  decide +kernel
def t56735 : CertTree := (.branch false t93581 [(2,t93582),(5,t93583),(7,t93584)])
theorem t56735_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,5,0,8,6] [] [] t56735 = true := by
  dsimp only [t56735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93581_ok,t93582_ok,t93583_ok,t93584_ok]
  decide +kernel
def t56734 : CertTree := (.branch false t93577 [(2,t93578),(5,t93579),(8,t93580)])
theorem t56734_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,5,8,0,6] [] [] t56734 = true := by
  dsimp only [t56734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93577_ok,t93578_ok,t93579_ok,t93580_ok]
  decide +kernel
def t56733 : CertTree := (.branch false t93573 [(2,t93574),(7,t93575),(8,t93576)])
theorem t56733_ok : checkTreeNode 11 72 9 [2,1,0,7,4,8,5,0,0,6] [] [] t56733 = true := by
  dsimp only [t56733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93573_ok,t93574_ok,t93575_ok,t93576_ok]
  decide +kernel
def t56732 : CertTree := (.conflictDup 0 3 3 5)
theorem t56732_ok : checkTreeNode 11 72 9 [2,1,8,7,4,0,5,0,0,6] [] [] t56732 = true := by
  decide +kernel
def t56731 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56731_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,5,0,0,6] [8] [] t56731 = true := by
  decide +kernel
def t56730 : CertTree := (.branch false t93568 [(3,t93569),(5,t93570),(7,t93571),(8,t93572)])
theorem t56730_ok : checkTreeNode 11 72 9 [2,1,7,0,4,0,5,0,0,6] [] [] t56730 = true := by
  dsimp only [t56730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93568_ok,t93569_ok,t93570_ok,t93571_ok,t93572_ok]
  decide +kernel
def t56729 : CertTree := (.conflictDup 6 8 8 10)
theorem t56729_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,8,6,7] [] [] t56729 = true := by
  decide +kernel
def t56728 : CertTree := (.conflictDup 5 7 8 10)
theorem t56728_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,5,0,6,7] [] [] t56728 = true := by
  decide +kernel
def t56727 : CertTree := (.branch false t93564 [(2,t93565),(5,t93566),(7,t93567)])
theorem t56727_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,5,0,6,7] [] [] t56727 = true := by
  dsimp only [t56727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93564_ok,t93565_ok,t93566_ok,t93567_ok]
  decide +kernel
def t56726 : CertTree := (.advance 1 3 t93563)
theorem t56726_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,5,0,6,7] [] [] t56726 = true := by
  dsimp only [t56726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93563_ok]
  decide +kernel
def t56725 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t56725_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,0,6,7] [8] [] t56725 = true := by
  decide +kernel
def t56724 : CertTree := (.branch false t93559 [(2,t93560),(3,t93561),(5,t93562)])
theorem t56724_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,7,6,8] [] [] t56724 = true := by
  dsimp only [t56724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93559_ok,t93560_ok,t93561_ok,t93562_ok]
  decide +kernel
def t56723 : CertTree := (.conflictDup 5 7 7 9)
theorem t56723_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,5,7,6,0] [] [] t56723 = true := by
  decide +kernel
def t56722 : CertTree := (.conflictDup 3 5 6 8)
theorem t56722_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,5,7,6,0] [] [] t56722 = true := by
  decide +kernel
def t56721 : CertTree := (.dual 11 [(1,p 0xa94a48a520528e44731468a41842082102),(1,p 0x54a52452903c63142908),(2,p 0xa94a4863182108)] [])
theorem t56721_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,5,7,6,0] [] [] t56721 = true := by
  decide +kernel
def t56720 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t56720_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,7,6,0] [8] [] t56720 = true := by
  decide +kernel
def t56719 : CertTree := (.branch false t93555 [(2,t93556),(3,t93557),(7,t93558)])
theorem t56719_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,5,0,6,8] [] [] t56719 = true := by
  dsimp only [t56719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93555_ok,t93556_ok,t93557_ok,t93558_ok]
  decide +kernel
def t56718 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56718_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,5,8,6,0] [] [] t56718 = true := by
  decide +kernel
def t56717 : CertTree := (.conflictDup 3 5 5 7)
theorem t56717_ok : checkTreeNode 11 72 9 [2,1,0,8,4,7,5,0,6,0] [] [] t56717 = true := by
  decide +kernel
def t56716 : CertTree := (.conflictDup 0 3 4 6)
theorem t56716_ok : checkTreeNode 11 72 9 [2,1,8,0,4,7,5,0,6,0] [] [] t56716 = true := by
  decide +kernel
def t56715 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56715_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,5,0,6,0] [8] [] t56715 = true := by
  decide +kernel
def t56714 : CertTree := (.branch false t93551 [(2,t93552),(3,t93553),(5,t93554)])
theorem t56714_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,6,8,7] [] [] t56714 = true := by
  dsimp only [t56714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93551_ok,t93552_ok,t93553_ok,t93554_ok]
  decide +kernel
def t56713 : CertTree := (.dual 10003 [(667,p 0x54a4a0524e29261292912c518828c2),(1333,p 0xa92940b1c318818c2)] [])
theorem t56713_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,5,6,0,7] [] [] t56713 = true := by
  decide +kernel
def t56712 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2)] [])
theorem t56712_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,5,6,0,7] [] [] t56712 = true := by
  decide +kernel
def t56711 : CertTree := (.conflictDup 0 3 6 8)
theorem t56711_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,5,6,0,7] [] [] t56711 = true := by
  decide +kernel
def t56710 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t56710_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,6,0,7] [8] [] t56710 = true := by
  decide +kernel
def t56709 : CertTree := (.branch false t93547 [(2,t93548),(3,t93549),(5,t93550)])
theorem t56709_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,6,7,8] [] [] t56709 = true := by
  dsimp only [t56709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93547_ok,t93548_ok,t93549_ok,t93550_ok]
  decide +kernel
def t56708 : CertTree := (.conflictDup 5 7 7 9)
theorem t56708_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,5,6,7,0] [] [] t56708 = true := by
  decide +kernel
def t56707 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56707_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,5,6,7,0] [] [] t56707 = true := by
  decide +kernel
def t56706 : CertTree := (.conflictDup 0 3 6 8)
theorem t56706_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,5,6,7,0] [] [] t56706 = true := by
  decide +kernel
def t56705 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t56705_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,5,6,7,0] [8] [] t56705 = true := by
  decide +kernel
def t56704 : CertTree := (.conflictDup 4 7 8 10)
theorem t56704_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,5,0,8,7] [] [] t56704 = true := by
  decide +kernel
def t56703 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t56703_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,5,8,0,7] [] [] t56703 = true := by
  decide +kernel
def t56702 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56702_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,5,0,0,7] [] [] t56702 = true := by
  decide +kernel
def t56701 : CertTree := (.conflictDup 0 3 5 7)
theorem t56701_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,5,0,0,7] [] [] t56701 = true := by
  decide +kernel
def t56700 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t56700_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,5,0,0,7] [8] [] t56700 = true := by
  decide +kernel
def t29189 : CertTree := (.branch false t56746 [(2,t56747),(3,t56748),(5,t56749),(7,t56750)])
theorem t29189_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,0,7,6] [] [] t29189 = true := by
  dsimp only [t29189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56746_ok,t56747_ok,t56748_ok,t56749_ok,t56750_ok]
  decide +kernel
def t29188 : CertTree := (.branch false t56741 [(2,t56742),(3,t56743),(5,t56744),(8,t56745)])
theorem t29188_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,7,0,6] [] [] t29188 = true := by
  dsimp only [t29188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56741_ok,t56742_ok,t56743_ok,t56744_ok,t56745_ok]
  decide +kernel
def t29187 : CertTree := (.branch false t56736 [(2,t56737),(3,t56738),(7,t56739),(8,t56740)])
theorem t29187_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,5,0,0,6] [] [] t29187 = true := by
  dsimp only [t29187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56736_ok,t56737_ok,t56738_ok,t56739_ok,t56740_ok]
  decide +kernel
def t29186 : CertTree := (.branch false t56731 [(2,t56732),(5,t56733),(7,t56734),(8,t56735)])
theorem t29186_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,5,0,0,6] [] [] t29186 = true := by
  dsimp only [t29186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56731_ok,t56732_ok,t56733_ok,t56734_ok,t56735_ok]
  decide +kernel
def t29185 : CertTree := (.advance 1 3 t56730)
theorem t29185_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,5,0,0,6] [] [] t29185 = true := by
  dsimp only [t29185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56730_ok]
  decide +kernel
def t29184 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t29184_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,0,0,6] [7] [] t29184 = true := by
  decide +kernel
def t29183 : CertTree := (.branch false t56725 [(2,t56726),(3,t56727),(5,t56728),(7,t56729)])
theorem t29183_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,0,6,7] [] [] t29183 = true := by
  dsimp only [t29183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56725_ok,t56726_ok,t56727_ok,t56728_ok,t56729_ok]
  decide +kernel
def t29182 : CertTree := (.branch false t56720 [(2,t56721),(3,t56722),(5,t56723),(9,t56724)])
theorem t29182_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,7,6,0] [] [] t29182 = true := by
  dsimp only [t29182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56720_ok,t56721_ok,t56722_ok,t56723_ok,t56724_ok]
  decide +kernel
def t29181 : CertTree := (.branch false t56715 [(2,t56716),(3,t56717),(7,t56718),(9,t56719)])
theorem t29181_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,5,0,6,0] [] [] t29181 = true := by
  dsimp only [t29181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56715_ok,t56716_ok,t56717_ok,t56718_ok,t56719_ok]
  decide +kernel
def t29180 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t29180_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,5,0,6,0] [] [] t29180 = true := by
  decide +kernel
def t29179 : CertTree := (.dual 10000 [(1111,p 0x1529492a4a0e44731468a41852082902),(3333,p 0x14a508420318c),(3334,p 0x5294)] [])
theorem t29179_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,5,0,6,0] [] [] t29179 = true := by
  decide +kernel
def t29178 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t29178_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,0,6,0] [7] [] t29178 = true := by
  decide +kernel
def t29177 : CertTree := (.branch false t56710 [(2,t56711),(3,t56712),(5,t56713),(8,t56714)])
theorem t29177_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,6,0,7] [] [] t29177 = true := by
  dsimp only [t29177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56710_ok,t56711_ok,t56712_ok,t56713_ok,t56714_ok]
  decide +kernel
def t29176 : CertTree := (.branch false t56705 [(2,t56706),(3,t56707),(5,t56708),(9,t56709)])
theorem t29176_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,6,7,0] [] [] t29176 = true := by
  dsimp only [t29176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56705_ok,t56706_ok,t56707_ok,t56708_ok,t56709_ok]
  decide +kernel
def t29175 : CertTree := (.conflictDup 4 6 6 8)
theorem t29175_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,5,6,0,0] [] [] t29175 = true := by
  decide +kernel
def t29174 : CertTree := (.conflictDup 3 5 6 8)
theorem t29174_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,5,6,0,0] [] [] t29174 = true := by
  decide +kernel
def t29173 : CertTree := (.dual 10000 [(1111,p 0x1554a4a0524e4c831468a41852082902),(1111,p 0x5494a4318c),(4445,p 0x5294)] [])
theorem t29173_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,5,6,0,0] [] [] t29173 = true := by
  decide +kernel
def t29172 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29172_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,5,6,0,0] [7] [] t29172 = true := by
  decide +kernel
def t29171 : CertTree := (.branch false t56700 [(2,t56701),(3,t56702),(7,t56703),(8,t56704)])
theorem t29171_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,5,0,0,7] [] [] t29171 = true := by
  dsimp only [t29171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56700_ok,t56701_ok,t56702_ok,t56703_ok,t56704_ok]
  decide +kernel
def t29170 : CertTree := (.dual 9997 [(175,p 0x1529492a520e29061482913c718838c2),(351,p 0x1529492a520e290614829134618830c2),(1053,p 0x54a524990838b1c318818c2)] [])
theorem t29170_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,5,0,7,0] [] [] t29170 = true := by
  decide +kernel
def t29169 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t29169_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,5,7,0,0] [] [] t29169 = true := by
  decide +kernel
def t29168 : CertTree := (.conflictDup 3 5 5 7)
theorem t29168_ok : checkTreeNode 11 72 8 [2,1,0,7,4,6,5,0,0,0] [] [] t29168 = true := by
  decide +kernel
def t29167 : CertTree := (.conflictDup 0 3 4 6)
theorem t29167_ok : checkTreeNode 11 72 8 [2,1,7,0,4,6,5,0,0,0] [] [] t29167 = true := by
  decide +kernel
def t29166 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29166_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,5,0,0,0] [7] [] t29166 = true := by
  decide +kernel
def t12150 : CertTree := (.branch false t29184 [(2,t29185),(3,t29186),(5,t29187),(7,t29188),(8,t29189)])
theorem t12150_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,5,0,0,6] [] [] t12150 = true := by
  dsimp only [t12150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29184_ok,t29185_ok,t29186_ok,t29187_ok,t29188_ok,t29189_ok]
  decide +kernel
def t12149 : CertTree := (.branch false t29178 [(2,t29179),(3,t29180),(5,t29181),(7,t29182),(9,t29183)])
theorem t12149_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,5,0,6,0] [] [] t12149 = true := by
  dsimp only [t12149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29178_ok,t29179_ok,t29180_ok,t29181_ok,t29182_ok,t29183_ok]
  decide +kernel
def t12148 : CertTree := (.branch false t29172 [(2,t29173),(3,t29174),(5,t29175),(8,t29176),(9,t29177)])
theorem t12148_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,5,6,0,0] [] [] t12148 = true := by
  dsimp only [t12148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29172_ok,t29173_ok,t29174_ok,t29175_ok,t29176_ok,t29177_ok]
  decide +kernel
def t12147 : CertTree := (.branch false t29166 [(2,t29167),(3,t29168),(7,t29169),(8,t29170),(9,t29171)])
theorem t12147_ok : checkTreeNode 11 72 7 [2,1,0,0,4,6,5,0,0,0] [] [] t12147 = true := by
  dsimp only [t12147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29166_ok,t29167_ok,t29168_ok,t29169_ok,t29170_ok,t29171_ok]
  decide +kernel
def t12146 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12146_ok : checkTreeNode 11 72 7 [2,1,0,6,4,0,5,0,0,0] [] [] t12146 = true := by
  decide +kernel
def t12145 : CertTree := (.dual 1 [(1,p 0x2a99084063182108)] [])
theorem t12145_ok : checkTreeNode 11 72 7 [2,1,6,0,4,0,5,0,0,0] [] [] t12145 = true := by
  decide +kernel
def t12144 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t12144_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,5,0,0,0] [6] [] t12144 = true := by
  decide +kernel
def t3814 : CertTree := (.branch false t12144 [(2,t12145),(3,t12146),(5,t12147),(7,t12148),(8,t12149),(9,t12150)])
theorem t3814_ok : checkTreeNode 11 72 6 [2,1,0,0,4,0,5,0,0,0] [] [] t3814 = true := by
  dsimp only [t3814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12144_ok,t12145_ok,t12146_ok,t12147_ok,t12148_ok,t12149_ok,t12150_ok]
  decide +kernel
end Pure11L72
