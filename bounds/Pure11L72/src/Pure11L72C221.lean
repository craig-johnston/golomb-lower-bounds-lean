import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230514 : CertTree := (.conflictDup 1 5 6 9)
theorem t230514_ok : checkTreeNode 11 72 19 [8,1,5,18,3,7,12,4,11,2] [] [] t230514 = true := by
  decide +kernel
def t230513 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230513_ok : checkTreeNode 11 72 19 [8,1,5,0,3,7,12,4,11,2] [18] [] t230513 = true := by
  decide +kernel
def t230512 : CertTree := (.conflictDup 2 5 6 10)
theorem t230512_ok : checkTreeNode 11 72 19 [5,1,8,18,3,7,12,4,11,2] [] [] t230512 = true := by
  decide +kernel
def t230511 : CertTree := (.dual 1 [] [])
theorem t230511_ok : checkTreeNode 11 72 19 [5,1,8,0,3,7,12,4,11,2] [18] [] t230511 = true := by
  decide +kernel
def t230201 : CertTree := (.branch false t230513 [(3,t230514)])
theorem t230201_ok : checkTreeNode 11 72 18 [8,1,5,0,3,7,12,4,11,2] [] [] t230201 = true := by
  dsimp only [t230201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230513_ok,t230514_ok]
  decide +kernel
def t230200 : CertTree := (.branch false t230511 [(3,t230512)])
theorem t230200_ok : checkTreeNode 11 72 18 [5,1,8,0,3,7,12,4,11,2] [] [] t230200 = true := by
  dsimp only [t230200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230511_ok,t230512_ok]
  decide +kernel
def t229541 : CertTree := (.advance 7 10 t230201)
theorem t229541_ok : checkTreeNode 11 72 17 [8,1,5,0,3,7,12,4,11,2] [] [] t229541 = true := by
  dsimp only [t229541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230201_ok]
  decide +kernel
def t229540 : CertTree := (.advance 7 10 t230200)
theorem t229540_ok : checkTreeNode 11 72 17 [5,1,8,0,3,7,12,4,11,2] [] [] t229540 = true := by
  dsimp only [t229540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230200_ok]
  decide +kernel
def t229539 : CertTree := (.conflictDup 2 4 6 10)
theorem t229539_ok : checkTreeNode 11 72 17 [5,1,16,7,3,14,8,4,9,2] [] [] t229539 = true := by
  decide +kernel
def t229538 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t229538_ok : checkTreeNode 11 72 17 [5,1,0,7,3,14,8,4,9,2] [16] [] t229538 = true := by
  decide +kernel
def t227849 : CertTree := (.advance 6 8 t229541)
theorem t227849_ok : checkTreeNode 11 72 16 [8,1,5,0,3,7,12,4,11,2] [] [] t227849 = true := by
  dsimp only [t227849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229541_ok]
  decide +kernel
def t227848 : CertTree := (.advance 6 8 t229540)
theorem t227848_ok : checkTreeNode 11 72 16 [5,1,8,0,3,7,12,4,11,2] [] [] t227848 = true := by
  dsimp only [t227848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229540_ok]
  decide +kernel
def t227847 : CertTree := (.branch false t229538 [(2,t229539)])
theorem t227847_ok : checkTreeNode 11 72 16 [5,1,0,7,3,14,8,4,9,2] [] [] t227847 = true := by
  dsimp only [t227847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229538_ok,t229539_ok]
  decide +kernel
def t224616 : CertTree := (.advance 7 9 t227849)
theorem t224616_ok : checkTreeNode 11 72 15 [8,1,5,0,3,7,12,4,11,2] [] [] t224616 = true := by
  dsimp only [t224616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227849_ok]
  decide +kernel
def t224615 : CertTree := (.advance 7 9 t227848)
theorem t224615_ok : checkTreeNode 11 72 15 [5,1,8,0,3,7,12,4,11,2] [] [] t224615 = true := by
  dsimp only [t224615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227848_ok]
  decide +kernel
def t224614 : CertTree := (.advance 7 10 t227847)
theorem t224614_ok : checkTreeNode 11 72 15 [5,1,0,7,3,14,8,4,9,2] [] [] t224614 = true := by
  dsimp only [t224614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227847_ok]
  decide +kernel
def t224613 : CertTree := (.conflictDup 1 3 7 10)
theorem t224613_ok : checkTreeNode 11 72 15 [5,1,14,7,3,0,8,4,9,2] [] [] t224613 = true := by
  decide +kernel
def t224612 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224612_ok : checkTreeNode 11 72 15 [5,1,0,7,3,0,8,4,9,2] [14] [] t224612 = true := by
  decide +kernel
def t217226 : CertTree := (.conflictDup 4 6 7 10)
theorem t217226_ok : checkTreeNode 11 72 14 [6,1,0,8,3,13,5,4,10,2] [] [] t217226 = true := by
  decide +kernel
def t217225 : CertTree := (.conflictDup 1 3 7 9)
theorem t217225_ok : checkTreeNode 11 72 14 [6,1,13,8,3,0,5,4,10,2] [] [] t217225 = true := by
  decide +kernel
def t217224 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217224_ok : checkTreeNode 11 72 14 [6,1,0,8,3,0,5,4,10,2] [13] [] t217224 = true := by
  decide +kernel
def t217223 : CertTree := (.advance 0 3 t224616)
theorem t217223_ok : checkTreeNode 11 72 14 [8,1,5,0,3,7,12,4,11,2] [] [] t217223 = true := by
  dsimp only [t217223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224616_ok]
  decide +kernel
def t217222 : CertTree := (.advance 0 3 t224615)
theorem t217222_ok : checkTreeNode 11 72 14 [5,1,8,0,3,7,12,4,11,2] [] [] t217222 = true := by
  dsimp only [t217222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224615_ok]
  decide +kernel
def t217221 : CertTree := (.branch false t224612 [(2,t224613),(5,t224614)])
theorem t217221_ok : checkTreeNode 11 72 14 [5,1,0,7,3,0,8,4,9,2] [] [] t217221 = true := by
  dsimp only [t217221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224612_ok,t224613_ok,t224614_ok]
  decide +kernel
def t202282 : CertTree := (.branch false t217224 [(2,t217225),(5,t217226)])
theorem t202282_ok : checkTreeNode 11 72 13 [6,1,0,8,3,0,5,4,10,2] [] [] t202282 = true := by
  dsimp only [t202282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217224_ok,t217225_ok,t217226_ok]
  decide +kernel
def t202281 : CertTree := (.conflictDup 5 7 7 10)
theorem t202281_ok : checkTreeNode 11 72 13 [6,1,9,0,3,5,12,4,11,2] [] [] t202281 = true := by
  decide +kernel
def t202280 : CertTree := (.conflictDup 3 5 7 9)
theorem t202280_ok : checkTreeNode 11 72 13 [6,1,9,12,3,5,0,4,11,2] [] [] t202280 = true := by
  decide +kernel
def t202279 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202279_ok : checkTreeNode 11 72 13 [6,1,9,0,3,5,0,4,11,2] [12] [] t202279 = true := by
  decide +kernel
def t202278 : CertTree := (.conflictDup 4 6 7 10)
theorem t202278_ok : checkTreeNode 11 72 13 [6,1,0,5,3,12,10,4,9,2] [] [] t202278 = true := by
  decide +kernel
def t202277 : CertTree := (.conflictDup 1 3 7 9)
theorem t202277_ok : checkTreeNode 11 72 13 [6,1,12,5,3,0,10,4,9,2] [] [] t202277 = true := by
  decide +kernel
def t202276 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202276_ok : checkTreeNode 11 72 13 [6,1,0,5,3,0,10,4,9,2] [12] [] t202276 = true := by
  decide +kernel
def t202275 : CertTree := (.advance 8 10 t217223)
theorem t202275_ok : checkTreeNode 11 72 13 [8,1,5,0,3,7,12,4,11,2] [] [] t202275 = true := by
  dsimp only [t202275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217223_ok]
  decide +kernel
def t202274 : CertTree := (.conflictDup 2 4 7 10)
theorem t202274_ok : checkTreeNode 11 72 13 [8,1,5,12,3,7,0,4,11,2] [] [] t202274 = true := by
  decide +kernel
def t202273 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202273_ok : checkTreeNode 11 72 13 [8,1,5,0,3,7,0,4,11,2] [12] [] t202273 = true := by
  decide +kernel
def t202272 : CertTree := (.conflictDup 0 3 8 10)
theorem t202272_ok : checkTreeNode 11 72 13 [5,1,8,0,3,10,7,4,12,2] [] [] t202272 = true := by
  decide +kernel
def t202271 : CertTree := (.conflictDup 1 4 5 8)
theorem t202271_ok : checkTreeNode 11 72 13 [5,1,8,12,3,10,7,4,0,2] [] [] t202271 = true := by
  decide +kernel
def t202270 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202270_ok : checkTreeNode 11 72 13 [5,1,8,0,3,10,7,4,0,2] [12] [] t202270 = true := by
  decide +kernel
def t202269 : CertTree := (.advance 8 10 t217222)
theorem t202269_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,12,4,11,2] [] [] t202269 = true := by
  dsimp only [t202269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217222_ok]
  decide +kernel
def t202268 : CertTree := (.conflictDup 3 5 7 9)
theorem t202268_ok : checkTreeNode 11 72 13 [5,1,8,12,3,7,0,4,11,2] [] [] t202268 = true := by
  decide +kernel
def t202267 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202267_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,0,4,11,2] [12] [] t202267 = true := by
  decide +kernel
def t202266 : CertTree := (.conflictDup 0 3 8 10)
theorem t202266_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,11,4,12,2] [] [] t202266 = true := by
  decide +kernel
def t202265 : CertTree := (.conflictDup 3 5 6 8)
theorem t202265_ok : checkTreeNode 11 72 13 [5,1,8,12,3,7,11,4,0,2] [] [] t202265 = true := by
  decide +kernel
def t202264 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202264_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,11,4,0,2] [12] [] t202264 = true := by
  decide +kernel
def t202263 : CertTree := (.advance 7 9 t217221)
theorem t202263_ok : checkTreeNode 11 72 13 [5,1,0,7,3,0,8,4,9,2] [] [] t202263 = true := by
  dsimp only [t202263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217221_ok]
  decide +kernel
def t202262 : CertTree := (.conflictDup 3 6 7 10)
theorem t202262_ok : checkTreeNode 11 72 13 [5,1,0,7,3,8,9,4,12,2] [] [] t202262 = true := by
  decide +kernel
def t202261 : CertTree := (.conflictDup 1 3 6 8)
theorem t202261_ok : checkTreeNode 11 72 13 [5,1,12,7,3,8,9,4,0,2] [] [] t202261 = true := by
  decide +kernel
def t202260 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202260_ok : checkTreeNode 11 72 13 [5,1,0,7,3,8,9,4,0,2] [12] [] t202260 = true := by
  decide +kernel
def t175908 : CertTree := (.advance 8 10 t202282)
theorem t175908_ok : checkTreeNode 11 72 12 [6,1,0,8,3,0,5,4,10,2] [] [] t175908 = true := by
  dsimp only [t175908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202282_ok]
  decide +kernel
def t175907 : CertTree := (.branch false t202279 [(3,t202280),(6,t202281)])
theorem t175907_ok : checkTreeNode 11 72 12 [6,1,9,0,3,5,0,4,11,2] [] [] t175907 = true := by
  dsimp only [t175907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202279_ok,t202280_ok,t202281_ok]
  decide +kernel
def t175906 : CertTree := (.conflictDup 0 3 5 7)
theorem t175906_ok : checkTreeNode 11 72 12 [6,1,9,0,3,5,11,4,0,2] [] [] t175906 = true := by
  decide +kernel
def t175905 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t175905_ok : checkTreeNode 11 72 12 [6,1,9,11,3,5,0,4,0,2] [] [] t175905 = true := by
  decide +kernel
def t175904 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175904_ok : checkTreeNode 11 72 12 [6,1,9,0,3,5,0,4,0,2] [11] [] t175904 = true := by
  decide +kernel
def t175903 : CertTree := (.branch false t202276 [(2,t202277),(5,t202278)])
theorem t175903_ok : checkTreeNode 11 72 12 [6,1,0,5,3,0,10,4,9,2] [] [] t175903 = true := by
  dsimp only [t175903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202276_ok,t202277_ok,t202278_ok]
  decide +kernel
def t175902 : CertTree := (.conflictDup 4 6 7 9)
theorem t175902_ok : checkTreeNode 11 72 12 [6,1,0,5,3,11,9,4,10,2] [] [] t175902 = true := by
  decide +kernel
def t175901 : CertTree := (.conflictDup 1 3 8 10)
theorem t175901_ok : checkTreeNode 11 72 12 [6,1,11,5,3,0,9,4,10,2] [] [] t175901 = true := by
  decide +kernel
def t175900 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175900_ok : checkTreeNode 11 72 12 [6,1,0,5,3,0,9,4,10,2] [11] [] t175900 = true := by
  decide +kernel
def t175899 : CertTree := (.branch false t202273 [(3,t202274),(6,t202275)])
theorem t175899_ok : checkTreeNode 11 72 12 [8,1,5,0,3,7,0,4,11,2] [] [] t175899 = true := by
  dsimp only [t175899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202273_ok,t202274_ok,t202275_ok]
  decide +kernel
def t175898 : CertTree := (.dual 7 [(1,p 0x54a4a0524e34520c2904)] [])
theorem t175898_ok : checkTreeNode 11 72 12 [8,1,5,0,3,7,11,4,0,2] [] [] t175898 = true := by
  decide +kernel
def t175897 : CertTree := (.conflictDup 0 3 3 5)
theorem t175897_ok : checkTreeNode 11 72 12 [8,1,5,11,3,7,0,4,0,2] [] [] t175897 = true := by
  decide +kernel
def t175896 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175896_ok : checkTreeNode 11 72 12 [8,1,5,0,3,7,0,4,0,2] [11] [] t175896 = true := by
  decide +kernel
def t175895 : CertTree := (.conflictDup 0 3 8 10)
theorem t175895_ok : checkTreeNode 11 72 12 [7,1,5,0,3,9,10,4,11,2] [] [] t175895 = true := by
  decide +kernel
def t175894 : CertTree := (.conflictDup 3 5 6 8)
theorem t175894_ok : checkTreeNode 11 72 12 [7,1,5,11,3,9,10,4,0,2] [] [] t175894 = true := by
  decide +kernel
def t175893 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175893_ok : checkTreeNode 11 72 12 [7,1,5,0,3,9,10,4,0,2] [11] [] t175893 = true := by
  decide +kernel
def t175892 : CertTree := (.branch false t202270 [(3,t202271),(8,t202272)])
theorem t175892_ok : checkTreeNode 11 72 12 [5,1,8,0,3,10,7,4,0,2] [] [] t175892 = true := by
  dsimp only [t175892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202270_ok,t202271_ok,t202272_ok]
  decide +kernel
def t175891 : CertTree := (.branch false t202267 [(3,t202268),(6,t202269)])
theorem t175891_ok : checkTreeNode 11 72 12 [5,1,8,0,3,7,0,4,11,2] [] [] t175891 = true := by
  dsimp only [t175891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202267_ok,t202268_ok,t202269_ok]
  decide +kernel
def t175890 : CertTree := (.branch false t202264 [(3,t202265),(8,t202266)])
theorem t175890_ok : checkTreeNode 11 72 12 [5,1,8,0,3,7,11,4,0,2] [] [] t175890 = true := by
  dsimp only [t175890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202264_ok,t202265_ok,t202266_ok]
  decide +kernel
def t175889 : CertTree := (.conflictDup 0 3 3 5)
theorem t175889_ok : checkTreeNode 11 72 12 [5,1,8,11,3,7,0,4,0,2] [] [] t175889 = true := by
  decide +kernel
def t175888 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175888_ok : checkTreeNode 11 72 12 [5,1,8,0,3,7,0,4,0,2] [11] [] t175888 = true := by
  decide +kernel
def t175887 : CertTree := (.advance 6 8 t202263)
theorem t175887_ok : checkTreeNode 11 72 12 [5,1,0,7,3,0,8,4,9,2] [] [] t175887 = true := by
  dsimp only [t175887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202263_ok]
  decide +kernel
def t175886 : CertTree := (.branch false t202260 [(2,t202261),(8,t202262)])
theorem t175886_ok : checkTreeNode 11 72 12 [5,1,0,7,3,8,9,4,0,2] [] [] t175886 = true := by
  dsimp only [t175886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202260_ok,t202261_ok,t202262_ok]
  decide +kernel
def t175885 : CertTree := (.conflictDup 0 3 8 10)
theorem t175885_ok : checkTreeNode 11 72 12 [5,1,7,0,3,9,10,4,11,2] [] [] t175885 = true := by
  decide +kernel
def t175884 : CertTree := (.conflictDup 3 5 6 8)
theorem t175884_ok : checkTreeNode 11 72 12 [5,1,7,11,3,9,10,4,0,2] [] [] t175884 = true := by
  decide +kernel
def t175883 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175883_ok : checkTreeNode 11 72 12 [5,1,7,0,3,9,10,4,0,2] [11] [] t175883 = true := by
  decide +kernel
def t141410 : CertTree := (.advance 3 5 t175908)
theorem t141410_ok : checkTreeNode 11 72 11 [6,1,0,8,3,0,5,4,10,2] [] [] t141410 = true := by
  dsimp only [t141410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175908_ok]
  decide +kernel
def t141409 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141409_ok : checkTreeNode 11 72 11 [6,1,0,8,3,10,5,4,0,2] [] [] t141409 = true := by
  decide +kernel
def t141408 : CertTree := (.conflictDup 1 3 3 5)
theorem t141408_ok : checkTreeNode 11 72 11 [6,1,10,8,3,0,5,4,0,2] [] [] t141408 = true := by
  decide +kernel
def t141407 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141407_ok : checkTreeNode 11 72 11 [6,1,0,8,3,0,5,4,0,2] [10] [] t141407 = true := by
  decide +kernel
def t141406 : CertTree := (.conflictDup 5 7 7 10)
theorem t141406_ok : checkTreeNode 11 72 11 [6,1,0,0,3,5,10,4,9,2] [] [] t141406 = true := by
  decide +kernel
def t141405 : CertTree := (.conflictDup 3 5 7 9)
theorem t141405_ok : checkTreeNode 11 72 11 [6,1,0,10,3,5,0,4,9,2] [] [] t141405 = true := by
  decide +kernel
def t141404 : CertTree := (.conflictDup 1 3 8 10)
theorem t141404_ok : checkTreeNode 11 72 11 [6,1,10,0,3,5,0,4,9,2] [] [] t141404 = true := by
  decide +kernel
def t141403 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t141403_ok : checkTreeNode 11 72 11 [6,1,0,0,3,5,0,4,9,2] [10] [] t141403 = true := by
  decide +kernel
def t141402 : CertTree := (.conflictDup 3 5 8 10)
theorem t141402_ok : checkTreeNode 11 72 11 [6,1,0,9,3,5,0,4,10,2] [] [] t141402 = true := by
  decide +kernel
def t141401 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t141401_ok : checkTreeNode 11 72 11 [6,1,0,9,3,5,10,4,0,2] [] [] t141401 = true := by
  decide +kernel
def t141400 : CertTree := (.conflictDup 0 3 3 6)
theorem t141400_ok : checkTreeNode 11 72 11 [6,1,10,9,3,5,0,4,0,2] [] [] t141400 = true := by
  decide +kernel
def t141399 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141399_ok : checkTreeNode 11 72 11 [6,1,0,9,3,5,0,4,0,2] [10] [] t141399 = true := by
  decide +kernel
def t141398 : CertTree := (.branch false t175904 [(3,t175905),(6,t175906),(8,t175907)])
theorem t141398_ok : checkTreeNode 11 72 11 [6,1,9,0,3,5,0,4,0,2] [] [] t141398 = true := by
  dsimp only [t141398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175904_ok,t175905_ok,t175906_ok,t175907_ok]
  decide +kernel
def t141397 : CertTree := (.advance 8 10 t175903)
theorem t141397_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,10,4,9,2] [] [] t141397 = true := by
  dsimp only [t141397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175903_ok]
  decide +kernel
def t141396 : CertTree := (.conflictDup 4 6 7 9)
theorem t141396_ok : checkTreeNode 11 72 11 [6,1,0,5,3,10,0,4,9,2] [] [] t141396 = true := by
  decide +kernel
def t141395 : CertTree := (.conflictDup 1 3 8 10)
theorem t141395_ok : checkTreeNode 11 72 11 [6,1,10,5,3,0,0,4,9,2] [] [] t141395 = true := by
  decide +kernel
def t141394 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t141394_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,0,4,9,2] [10] [] t141394 = true := by
  decide +kernel
def t141393 : CertTree := (.branch false t175900 [(2,t175901),(5,t175902)])
theorem t141393_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,9,4,10,2] [] [] t141393 = true := by
  dsimp only [t141393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175900_ok,t175901_ok,t175902_ok]
  decide +kernel
def t141392 : CertTree := (.conflictDup 4 6 6 8)
theorem t141392_ok : checkTreeNode 11 72 11 [6,1,0,5,3,10,9,4,0,2] [] [] t141392 = true := by
  decide +kernel
def t141391 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t141391_ok : checkTreeNode 11 72 11 [6,1,10,5,3,0,9,4,0,2] [] [] t141391 = true := by
  decide +kernel
def t141390 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141390_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,9,4,0,2] [10] [] t141390 = true := by
  decide +kernel
def t141389 : CertTree := (.conflictDup 4 6 8 10)
theorem t141389_ok : checkTreeNode 11 72 11 [6,1,0,5,3,9,0,4,10,2] [] [] t141389 = true := by
  decide +kernel
def t141388 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t141388_ok : checkTreeNode 11 72 11 [6,1,0,5,3,9,10,4,0,2] [] [] t141388 = true := by
  decide +kernel
def t141387 : CertTree := (.conflictDup 0 3 3 6)
theorem t141387_ok : checkTreeNode 11 72 11 [6,1,10,5,3,9,0,4,0,2] [] [] t141387 = true := by
  decide +kernel
def t141386 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141386_ok : checkTreeNode 11 72 11 [6,1,0,5,3,9,0,4,0,2] [10] [] t141386 = true := by
  decide +kernel
def t141385 : CertTree := (.branch false t175896 [(3,t175897),(6,t175898),(8,t175899)])
theorem t141385_ok : checkTreeNode 11 72 11 [8,1,5,0,3,7,0,4,0,2] [] [] t141385 = true := by
  dsimp only [t141385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175896_ok,t175897_ok,t175898_ok,t175899_ok]
  decide +kernel
def t141384 : CertTree := (.conflictDup 4 6 8 10)
theorem t141384_ok : checkTreeNode 11 72 11 [7,1,5,0,3,9,0,4,10,2] [] [] t141384 = true := by
  decide +kernel
def t141383 : CertTree := (.branch false t175893 [(3,t175894),(8,t175895)])
theorem t141383_ok : checkTreeNode 11 72 11 [7,1,5,0,3,9,10,4,0,2] [] [] t141383 = true := by
  dsimp only [t141383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175893_ok,t175894_ok,t175895_ok]
  decide +kernel
def t141382 : CertTree := (.conflictDup 0 3 3 5)
theorem t141382_ok : checkTreeNode 11 72 11 [7,1,5,10,3,9,0,4,0,2] [] [] t141382 = true := by
  decide +kernel
def t141381 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t141381_ok : checkTreeNode 11 72 11 [7,1,5,0,3,9,0,4,0,2] [10] [] t141381 = true := by
  decide +kernel
def t141380 : CertTree := (.conflictDup 0 3 7 9)
theorem t141380_ok : checkTreeNode 11 72 11 [5,1,8,0,3,0,7,4,10,2] [] [] t141380 = true := by
  decide +kernel
def t141379 : CertTree := (.advance 6 8 t175892)
theorem t141379_ok : checkTreeNode 11 72 11 [5,1,8,0,3,10,7,4,0,2] [] [] t141379 = true := by
  dsimp only [t141379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175892_ok]
  decide +kernel
def t141378 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141378_ok : checkTreeNode 11 72 11 [5,1,8,10,3,0,7,4,0,2] [] [] t141378 = true := by
  decide +kernel
def t141377 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141377_ok : checkTreeNode 11 72 11 [5,1,8,0,3,0,7,4,0,2] [10] [] t141377 = true := by
  decide +kernel
def t141376 : CertTree := (.branch false t175888 [(3,t175889),(6,t175890),(8,t175891)])
theorem t141376_ok : checkTreeNode 11 72 11 [5,1,8,0,3,7,0,4,0,2] [] [] t141376 = true := by
  dsimp only [t141376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175888_ok,t175889_ok,t175890_ok,t175891_ok]
  decide +kernel
def t141375 : CertTree := (.advance 8 10 t175887)
theorem t141375_ok : checkTreeNode 11 72 11 [5,1,0,7,3,0,8,4,9,2] [] [] t141375 = true := by
  dsimp only [t141375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175887_ok]
  decide +kernel
def t141374 : CertTree := (.advance 4 6 t175886)
theorem t141374_ok : checkTreeNode 11 72 11 [5,1,0,7,3,8,9,4,0,2] [] [] t141374 = true := by
  dsimp only [t141374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175886_ok]
  decide +kernel
def t141373 : CertTree := (.conflictDup 4 6 8 10)
theorem t141373_ok : checkTreeNode 11 72 11 [5,1,7,0,3,9,0,4,10,2] [] [] t141373 = true := by
  decide +kernel
def t141372 : CertTree := (.branch false t175883 [(3,t175884),(8,t175885)])
theorem t141372_ok : checkTreeNode 11 72 11 [5,1,7,0,3,9,10,4,0,2] [] [] t141372 = true := by
  dsimp only [t141372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175883_ok,t175884_ok,t175885_ok]
  decide +kernel
def t141371 : CertTree := (.conflictDup 0 3 3 5)
theorem t141371_ok : checkTreeNode 11 72 11 [5,1,7,10,3,9,0,4,0,2] [] [] t141371 = true := by
  decide +kernel
def t141370 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t141370_ok : checkTreeNode 11 72 11 [5,1,7,0,3,9,0,4,0,2] [10] [] t141370 = true := by
  decide +kernel
def t102006 : CertTree := (.branch false t141407 [(2,t141408),(5,t141409),(8,t141410)])
theorem t102006_ok : checkTreeNode 11 72 10 [6,1,0,8,3,0,5,4,0,2] [] [] t102006 = true := by
  dsimp only [t102006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141407_ok,t141408_ok,t141409_ok,t141410_ok]
  decide +kernel
def t102005 : CertTree := (.branch false t141403 [(2,t141404),(3,t141405),(6,t141406)])
theorem t102005_ok : checkTreeNode 11 72 10 [6,1,0,0,3,5,0,4,9,2] [] [] t102005 = true := by
  dsimp only [t102005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141403_ok,t141404_ok,t141405_ok,t141406_ok]
  decide +kernel
def t102004 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f34618830c2),(555,p 0xa94940d1c318818c2),(556,p 0xa94940b1c318818c2)] [])
theorem t102004_ok : checkTreeNode 11 72 10 [6,1,0,0,3,5,9,4,0,2] [] [] t102004 = true := by
  decide +kernel
def t102003 : CertTree := (.branch false t141399 [(2,t141400),(6,t141401),(8,t141402)])
theorem t102003_ok : checkTreeNode 11 72 10 [6,1,0,9,3,5,0,4,0,2] [] [] t102003 = true := by
  dsimp only [t102003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141399_ok,t141400_ok,t141401_ok,t141402_ok]
  decide +kernel
def t102002 : CertTree := (.advance 1 3 t141398)
theorem t102002_ok : checkTreeNode 11 72 10 [6,1,9,0,3,5,0,4,0,2] [] [] t102002 = true := by
  dsimp only [t102002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141398_ok]
  decide +kernel
def t102001 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t102001_ok : checkTreeNode 11 72 10 [6,1,0,0,3,5,0,4,0,2] [9] [] t102001 = true := by
  decide +kernel
def t102000 : CertTree := (.branch false t141394 [(2,t141395),(5,t141396),(6,t141397)])
theorem t102000_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,0,4,9,2] [] [] t102000 = true := by
  dsimp only [t102000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141394_ok,t141395_ok,t141396_ok,t141397_ok]
  decide +kernel
def t101999 : CertTree := (.branch false t141390 [(2,t141391),(5,t141392),(8,t141393)])
theorem t101999_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,9,4,0,2] [] [] t101999 = true := by
  dsimp only [t101999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141390_ok,t141391_ok,t141392_ok,t141393_ok]
  decide +kernel
def t101998 : CertTree := (.branch false t141386 [(2,t141387),(6,t141388),(8,t141389)])
theorem t101998_ok : checkTreeNode 11 72 10 [6,1,0,5,3,9,0,4,0,2] [] [] t101998 = true := by
  dsimp only [t101998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141386_ok,t141387_ok,t141388_ok,t141389_ok]
  decide +kernel
def t101997 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101997_ok : checkTreeNode 11 72 10 [6,1,9,5,3,0,0,4,0,2] [] [] t101997 = true := by
  decide +kernel
def t101996 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t101996_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,0,4,0,2] [9] [] t101996 = true := by
  decide +kernel
def t101995 : CertTree := (.advance 4 6 t141385)
theorem t101995_ok : checkTreeNode 11 72 10 [8,1,5,0,3,7,0,4,0,2] [] [] t101995 = true := by
  dsimp only [t101995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141385_ok]
  decide +kernel
def t101994 : CertTree := (.conflictDup 0 3 7 9)
theorem t101994_ok : checkTreeNode 11 72 10 [7,1,5,0,3,0,0,4,9,2] [] [] t101994 = true := by
  decide +kernel
def t101993 : CertTree := (.conflictDup 0 3 6 8)
theorem t101993_ok : checkTreeNode 11 72 10 [7,1,5,0,3,0,9,4,0,2] [] [] t101993 = true := by
  decide +kernel
def t101992 : CertTree := (.branch false t141381 [(3,t141382),(6,t141383),(8,t141384)])
theorem t101992_ok : checkTreeNode 11 72 10 [7,1,5,0,3,9,0,4,0,2] [] [] t101992 = true := by
  dsimp only [t101992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141381_ok,t141382_ok,t141383_ok,t141384_ok]
  decide +kernel
def t101991 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101991_ok : checkTreeNode 11 72 10 [7,1,5,9,3,0,0,4,0,2] [] [] t101991 = true := by
  decide +kernel
def t101990 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101990_ok : checkTreeNode 11 72 10 [7,1,5,0,3,0,0,4,0,2] [9] [] t101990 = true := by
  decide +kernel
def t101989 : CertTree := (.conflictDup 4 6 7 9)
theorem t101989_ok : checkTreeNode 11 72 10 [5,1,0,0,3,9,7,4,8,2] [] [] t101989 = true := by
  decide +kernel
def t101988 : CertTree := (.conflictDup 3 5 7 9)
theorem t101988_ok : checkTreeNode 11 72 10 [5,1,0,9,3,0,7,4,8,2] [] [] t101988 = true := by
  decide +kernel
def t101987 : CertTree := (.conflictDup 1 3 8 10)
theorem t101987_ok : checkTreeNode 11 72 10 [5,1,9,0,3,0,7,4,8,2] [] [] t101987 = true := by
  decide +kernel
def t101986 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101986_ok : checkTreeNode 11 72 10 [5,1,0,0,3,0,7,4,8,2] [9] [] t101986 = true := by
  decide +kernel
def t101985 : CertTree := (.branch false t141377 [(3,t141378),(5,t141379),(8,t141380)])
theorem t101985_ok : checkTreeNode 11 72 10 [5,1,8,0,3,0,7,4,0,2] [] [] t101985 = true := by
  dsimp only [t101985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141377_ok,t141378_ok,t141379_ok,t141380_ok]
  decide +kernel
def t101984 : CertTree := (.conflictDup 5 7 7 10)
theorem t101984_ok : checkTreeNode 11 72 10 [5,1,0,0,3,7,8,4,9,2] [] [] t101984 = true := by
  decide +kernel
def t101983 : CertTree := (.conflictDup 3 5 6 8)
theorem t101983_ok : checkTreeNode 11 72 10 [5,1,0,9,3,7,8,4,0,2] [] [] t101983 = true := by
  decide +kernel
def t101982 : CertTree := (.conflictDup 0 3 5 7)
theorem t101982_ok : checkTreeNode 11 72 10 [5,1,9,0,3,7,8,4,0,2] [] [] t101982 = true := by
  decide +kernel
def t101981 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101981_ok : checkTreeNode 11 72 10 [5,1,0,0,3,7,8,4,0,2] [9] [] t101981 = true := by
  decide +kernel
def t101980 : CertTree := (.conflictDup 3 5 8 10)
theorem t101980_ok : checkTreeNode 11 72 10 [5,1,0,8,3,7,0,4,9,2] [] [] t101980 = true := by
  decide +kernel
def t101979 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t101979_ok : checkTreeNode 11 72 10 [5,1,0,8,3,7,9,4,0,2] [] [] t101979 = true := by
  decide +kernel
def t101978 : CertTree := (.conflictDup 1 3 4 6)
theorem t101978_ok : checkTreeNode 11 72 10 [5,1,9,8,3,7,0,4,0,2] [] [] t101978 = true := by
  decide +kernel
def t101977 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101977_ok : checkTreeNode 11 72 10 [5,1,0,8,3,7,0,4,0,2] [9] [] t101977 = true := by
  decide +kernel
def t101976 : CertTree := (.advance 4 6 t141376)
theorem t101976_ok : checkTreeNode 11 72 10 [5,1,8,0,3,7,0,4,0,2] [] [] t101976 = true := by
  dsimp only [t101976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141376_ok]
  decide +kernel
def t101975 : CertTree := (.advance 3 5 t141375)
theorem t101975_ok : checkTreeNode 11 72 10 [5,1,0,7,3,0,8,4,9,2] [] [] t101975 = true := by
  dsimp only [t101975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141375_ok]
  decide +kernel
def t101974 : CertTree := (.conflictDup 4 6 6 8)
theorem t101974_ok : checkTreeNode 11 72 10 [5,1,0,7,3,9,8,4,0,2] [] [] t101974 = true := by
  decide +kernel
def t101973 : CertTree := (.conflictDup 1 3 3 5)
theorem t101973_ok : checkTreeNode 11 72 10 [5,1,9,7,3,0,8,4,0,2] [] [] t101973 = true := by
  decide +kernel
def t101972 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101972_ok : checkTreeNode 11 72 10 [5,1,0,7,3,0,8,4,0,2] [9] [] t101972 = true := by
  decide +kernel
def t101971 : CertTree := (.conflictDup 4 6 8 10)
theorem t101971_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,0,4,9,2] [] [] t101971 = true := by
  decide +kernel
def t101970 : CertTree := (.advance 3 5 t141374)
theorem t101970_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,9,4,0,2] [] [] t101970 = true := by
  dsimp only [t101970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141374_ok]
  decide +kernel
def t101969 : CertTree := (.conflictDup 1 3 3 5)
theorem t101969_ok : checkTreeNode 11 72 10 [5,1,9,7,3,8,0,4,0,2] [] [] t101969 = true := by
  decide +kernel
def t101968 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101968_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,0,4,0,2] [9] [] t101968 = true := by
  decide +kernel
def t101967 : CertTree := (.conflictDup 0 3 7 9)
theorem t101967_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,0,4,9,2] [] [] t101967 = true := by
  decide +kernel
def t101966 : CertTree := (.conflictDup 0 3 6 8)
theorem t101966_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,9,4,0,2] [] [] t101966 = true := by
  decide +kernel
def t101965 : CertTree := (.branch false t141370 [(3,t141371),(6,t141372),(8,t141373)])
theorem t101965_ok : checkTreeNode 11 72 10 [5,1,7,0,3,9,0,4,0,2] [] [] t101965 = true := by
  dsimp only [t101965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141370_ok,t141371_ok,t141372_ok,t141373_ok]
  decide +kernel
def t101964 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x318c)] [])
theorem t101964_ok : checkTreeNode 11 72 10 [5,1,7,9,3,0,0,4,0,2] [] [] t101964 = true := by
  decide +kernel
def t101963 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101963_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,0,4,0,2] [9] [] t101963 = true := by
  decide +kernel
def t62983 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t62983_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,5,4,8,2] [] [] t62983 = true := by
  decide +kernel
def t62982 : CertTree := (.dual 8 [(1,p 0x15292814938f24418818c2),(1,p 0x14948b1c318818c2)] [])
theorem t62982_ok : checkTreeNode 11 72 9 [6,1,0,0,3,8,5,4,0,2] [] [] t62982 = true := by
  decide +kernel
def t62981 : CertTree := (.advance 6 8 t102006)
theorem t62981_ok : checkTreeNode 11 72 9 [6,1,0,8,3,0,5,4,0,2] [] [] t62981 = true := by
  dsimp only [t62981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102006_ok]
  decide +kernel
def t62980 : CertTree := (.conflictDup 1 3 6 8)
theorem t62980_ok : checkTreeNode 11 72 9 [6,1,8,0,3,0,5,4,0,2] [] [] t62980 = true := by
  decide +kernel
def t62979 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62979_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,5,4,0,2] [8] [] t62979 = true := by
  decide +kernel
def t62978 : CertTree := (.branch false t102001 [(2,t102002),(3,t102003),(6,t102004),(8,t102005)])
theorem t62978_ok : checkTreeNode 11 72 9 [6,1,0,0,3,5,0,4,0,2] [] [] t62978 = true := by
  dsimp only [t62978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102001_ok,t102002_ok,t102003_ok,t102004_ok,t102005_ok]
  decide +kernel
def t62977 : CertTree := (.branch false t101996 [(2,t101997),(5,t101998),(6,t101999),(8,t102000)])
theorem t62977_ok : checkTreeNode 11 72 9 [6,1,0,5,3,0,0,4,0,2] [] [] t62977 = true := by
  dsimp only [t62977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101996_ok,t101997_ok,t101998_ok,t101999_ok,t102000_ok]
  decide +kernel
def t62976 : CertTree := (.conflictDup 4 6 8 10)
theorem t62976_ok : checkTreeNode 11 72 9 [0,1,5,0,3,7,0,4,8,2] [] [] t62976 = true := by
  decide +kernel
def t62975 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f18830a410b),(2,p 0x15292814938d1483084109),(2,p 0x1529280a4207),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t62975_ok : checkTreeNode 11 72 9 [0,1,5,0,3,7,8,4,0,2] [] [] t62975 = true := by
  decide +kernel
def t62974 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t62974_ok : checkTreeNode 11 72 9 [0,1,5,8,3,7,0,4,0,2] [] [] t62974 = true := by
  decide +kernel
def t62973 : CertTree := (.advance 0 2 t101995)
theorem t62973_ok : checkTreeNode 11 72 9 [8,1,5,0,3,7,0,4,0,2] [] [] t62973 = true := by
  dsimp only [t62973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101995_ok]
  decide +kernel
def t62972 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t62972_ok : checkTreeNode 11 72 9 [0,1,5,0,3,7,0,4,0,2] [8] [] t62972 = true := by
  decide +kernel
def t62971 : CertTree := (.branch false t101990 [(3,t101991),(5,t101992),(6,t101993),(8,t101994)])
theorem t62971_ok : checkTreeNode 11 72 9 [7,1,5,0,3,0,0,4,0,2] [] [] t62971 = true := by
  dsimp only [t62971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101990_ok,t101991_ok,t101992_ok,t101993_ok,t101994_ok]
  decide +kernel
def t62970 : CertTree := (.branch false t101986 [(2,t101987),(3,t101988),(5,t101989)])
theorem t62970_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,7,4,8,2] [] [] t62970 = true := by
  dsimp only [t62970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101986_ok,t101987_ok,t101988_ok,t101989_ok]
  decide +kernel
def t62969 : CertTree := (.conflictDup 4 6 6 8)
theorem t62969_ok : checkTreeNode 11 72 9 [5,1,0,0,3,8,7,4,0,2] [] [] t62969 = true := by
  decide +kernel
def t62968 : CertTree := (.conflictDup 3 5 6 8)
theorem t62968_ok : checkTreeNode 11 72 9 [5,1,0,8,3,0,7,4,0,2] [] [] t62968 = true := by
  decide +kernel
def t62967 : CertTree := (.advance 1 3 t101985)
theorem t62967_ok : checkTreeNode 11 72 9 [5,1,8,0,3,0,7,4,0,2] [] [] t62967 = true := by
  dsimp only [t62967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101985_ok]
  decide +kernel
def t62966 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62966_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,7,4,0,2] [8] [] t62966 = true := by
  decide +kernel
def t62965 : CertTree := (.conflictDup 4 6 8 10)
theorem t62965_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,0,4,8,2] [] [] t62965 = true := by
  decide +kernel
def t62964 : CertTree := (.branch false t101981 [(2,t101982),(3,t101983),(8,t101984)])
theorem t62964_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,8,4,0,2] [] [] t62964 = true := by
  dsimp only [t62964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101981_ok,t101982_ok,t101983_ok,t101984_ok]
  decide +kernel
def t62963 : CertTree := (.branch false t101977 [(2,t101978),(6,t101979),(8,t101980)])
theorem t62963_ok : checkTreeNode 11 72 9 [5,1,0,8,3,7,0,4,0,2] [] [] t62963 = true := by
  dsimp only [t62963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101977_ok,t101978_ok,t101979_ok,t101980_ok]
  decide +kernel
def t62962 : CertTree := (.advance 1 3 t101976)
theorem t62962_ok : checkTreeNode 11 72 9 [5,1,8,0,3,7,0,4,0,2] [] [] t62962 = true := by
  dsimp only [t62962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101976_ok]
  decide +kernel
def t62961 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t62961_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,0,4,0,2] [8] [] t62961 = true := by
  decide +kernel
def t62960 : CertTree := (.conflictDup 3 5 8 10)
theorem t62960_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,0,4,8,2] [] [] t62960 = true := by
  decide +kernel
def t62959 : CertTree := (.branch false t101972 [(2,t101973),(5,t101974),(8,t101975)])
theorem t62959_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,8,4,0,2] [] [] t62959 = true := by
  dsimp only [t62959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101972_ok,t101973_ok,t101974_ok,t101975_ok]
  decide +kernel
def t62958 : CertTree := (.branch false t101968 [(2,t101969),(6,t101970),(8,t101971)])
theorem t62958_ok : checkTreeNode 11 72 9 [5,1,0,7,3,8,0,4,0,2] [] [] t62958 = true := by
  dsimp only [t62958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101968_ok,t101969_ok,t101970_ok,t101971_ok]
  decide +kernel
def t62957 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t62957_ok : checkTreeNode 11 72 9 [5,1,8,7,3,0,0,4,0,2] [] [] t62957 = true := by
  decide +kernel
def t62956 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62956_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,0,4,0,2] [8] [] t62956 = true := by
  decide +kernel
def t62955 : CertTree := (.branch false t101963 [(3,t101964),(5,t101965),(6,t101966),(8,t101967)])
theorem t62955_ok : checkTreeNode 11 72 9 [5,1,7,0,3,0,0,4,0,2] [] [] t62955 = true := by
  dsimp only [t62955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101963_ok,t101964_ok,t101965_ok,t101966_ok,t101967_ok]
  decide +kernel
def t32143 : CertTree := (.branch false t62979 [(2,t62980),(3,t62981),(5,t62982),(8,t62983)])
theorem t32143_ok : checkTreeNode 11 72 8 [6,1,0,0,3,0,5,4,0,2] [] [] t32143 = true := by
  dsimp only [t32143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62979_ok,t62980_ok,t62981_ok,t62982_ok,t62983_ok]
  decide +kernel
def t32142 : CertTree := (.advance 4 6 t62978)
theorem t32142_ok : checkTreeNode 11 72 8 [6,1,0,0,3,5,0,4,0,2] [] [] t32142 = true := by
  dsimp only [t32142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62978_ok]
  decide +kernel
def t32141 : CertTree := (.advance 3 5 t62977)
theorem t32141_ok : checkTreeNode 11 72 8 [6,1,0,5,3,0,0,4,0,2] [] [] t32141 = true := by
  dsimp only [t32141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62977_ok]
  decide +kernel
def t32140 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t32140_ok : checkTreeNode 11 72 8 [0,1,5,0,3,0,0,4,7,2] [] [] t32140 = true := by
  decide +kernel
def t32139 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t32139_ok : checkTreeNode 11 72 8 [0,1,5,0,3,0,7,4,0,2] [] [] t32139 = true := by
  decide +kernel
def t32138 : CertTree := (.branch false t62972 [(0,t62973),(3,t62974),(6,t62975),(8,t62976)])
theorem t32138_ok : checkTreeNode 11 72 8 [0,1,5,0,3,7,0,4,0,2] [] [] t32138 = true := by
  dsimp only [t32138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62972_ok,t62973_ok,t62974_ok,t62975_ok,t62976_ok]
  decide +kernel
def t32137 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t32137_ok : checkTreeNode 11 72 8 [0,1,5,7,3,0,0,4,0,2] [] [] t32137 = true := by
  decide +kernel
def t32136 : CertTree := (.advance 0 2 t62971)
theorem t32136_ok : checkTreeNode 11 72 8 [7,1,5,0,3,0,0,4,0,2] [] [] t32136 = true := by
  dsimp only [t32136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62971_ok]
  decide +kernel
def t32135 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t32135_ok : checkTreeNode 11 72 8 [0,1,5,0,3,0,0,4,0,2] [7] [] t32135 = true := by
  decide +kernel
def t32134 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t32134_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,0,4,7,2] [] [] t32134 = true := by
  decide +kernel
def t32133 : CertTree := (.branch false t62966 [(2,t62967),(3,t62968),(5,t62969),(8,t62970)])
theorem t32133_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,7,4,0,2] [] [] t32133 = true := by
  dsimp only [t32133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62966_ok,t62967_ok,t62968_ok,t62969_ok,t62970_ok]
  decide +kernel
def t32132 : CertTree := (.branch false t62961 [(2,t62962),(3,t62963),(6,t62964),(8,t62965)])
theorem t32132_ok : checkTreeNode 11 72 8 [5,1,0,0,3,7,0,4,0,2] [] [] t32132 = true := by
  dsimp only [t32132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62961_ok,t62962_ok,t62963_ok,t62964_ok,t62965_ok]
  decide +kernel
def t32131 : CertTree := (.branch false t62956 [(2,t62957),(5,t62958),(6,t62959),(8,t62960)])
theorem t32131_ok : checkTreeNode 11 72 8 [5,1,0,7,3,0,0,4,0,2] [] [] t32131 = true := by
  dsimp only [t32131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62956_ok,t62957_ok,t62958_ok,t62959_ok,t62960_ok]
  decide +kernel
def t32130 : CertTree := (.advance 1 3 t62955)
theorem t32130_ok : checkTreeNode 11 72 8 [5,1,7,0,3,0,0,4,0,2] [] [] t32130 = true := by
  dsimp only [t32130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62955_ok]
  decide +kernel
def t32129 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t32129_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,0,4,0,2] [7] [] t32129 = true := by
  decide +kernel
def t13547 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t13547_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,5,4,6,2] [] [] t13547 = true := by
  decide +kernel
def t13546 : CertTree := (.conflictDup 4 6 6 8)
theorem t13546_ok : checkTreeNode 11 72 7 [0,1,0,0,3,6,5,4,0,2] [] [] t13546 = true := by
  decide +kernel
def t13545 : CertTree := (.conflictDup 3 5 6 8)
theorem t13545_ok : checkTreeNode 11 72 7 [0,1,0,6,3,0,5,4,0,2] [] [] t13545 = true := by
  decide +kernel
def t13544 : CertTree := (.dual 7 [(1,p 0xa94940a49c990628b14830a4109)] [])
theorem t13544_ok : checkTreeNode 11 72 7 [0,1,6,0,3,0,5,4,0,2] [] [] t13544 = true := by
  decide +kernel
def t13543 : CertTree := (.advance 0 2 t32143)
theorem t13543_ok : checkTreeNode 11 72 7 [6,1,0,0,3,0,5,4,0,2] [] [] t13543 = true := by
  dsimp only [t13543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32143_ok]
  decide +kernel
def t13542 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t13542_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,5,4,0,2] [6] [] t13542 = true := by
  decide +kernel
def t13541 : CertTree := (.conflictDup 4 6 8 10)
theorem t13541_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,0,4,6,2] [] [] t13541 = true := by
  decide +kernel
def t13540 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13540_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,6,4,0,2] [] [] t13540 = true := by
  decide +kernel
def t13539 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13539_ok : checkTreeNode 11 72 7 [0,1,0,6,3,5,0,4,0,2] [] [] t13539 = true := by
  decide +kernel
def t13538 : CertTree := (.dual 10000 [(638,p 0xa94941528e614728f18830c410b),(213,p 0xa94941520e610728d18830c410b),(1170,p 0x149485),(3405,p 0x3)] [])
theorem t13538_ok : checkTreeNode 11 72 7 [0,1,6,0,3,5,0,4,0,2] [] [] t13538 = true := by
  decide +kernel
def t13537 : CertTree := (.advance 0 2 t32142)
theorem t13537_ok : checkTreeNode 11 72 7 [6,1,0,0,3,5,0,4,0,2] [] [] t13537 = true := by
  dsimp only [t13537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32142_ok]
  decide +kernel
def t13536 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13536_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,0,4,0,2] [6] [] t13536 = true := by
  decide +kernel
def t13535 : CertTree := (.conflictDup 3 5 8 10)
theorem t13535_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,0,4,6,2] [] [] t13535 = true := by
  decide +kernel
def t13534 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13534_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,6,4,0,2] [] [] t13534 = true := by
  decide +kernel
def t13533 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13533_ok : checkTreeNode 11 72 7 [0,1,0,5,3,6,0,4,0,2] [] [] t13533 = true := by
  decide +kernel
def t13532 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13532_ok : checkTreeNode 11 72 7 [0,1,6,5,3,0,0,4,0,2] [] [] t13532 = true := by
  decide +kernel
def t13531 : CertTree := (.advance 0 2 t32141)
theorem t13531_ok : checkTreeNode 11 72 7 [6,1,0,5,3,0,0,4,0,2] [] [] t13531 = true := by
  dsimp only [t13531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32141_ok]
  decide +kernel
def t13530 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13530_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,0,4,0,2] [6] [] t13530 = true := by
  decide +kernel
def t13529 : CertTree := (.branch false t32135 [(0,t32136),(3,t32137),(5,t32138),(6,t32139),(8,t32140)])
theorem t13529_ok : checkTreeNode 11 72 7 [0,1,5,0,3,0,0,4,0,2] [] [] t13529 = true := by
  dsimp only [t13529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32135_ok,t32136_ok,t32137_ok,t32138_ok,t32139_ok,t32140_ok]
  decide +kernel
def t13528 : CertTree := (.branch false t32129 [(2,t32130),(3,t32131),(5,t32132),(6,t32133),(8,t32134)])
theorem t13528_ok : checkTreeNode 11 72 7 [5,1,0,0,3,0,0,4,0,2] [] [] t13528 = true := by
  dsimp only [t13528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32129_ok,t32130_ok,t32131_ok,t32132_ok,t32133_ok,t32134_ok]
  decide +kernel
def t4397 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4397_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,4,5,2] [] [] t4397 = true := by
  decide +kernel
def t4396 : CertTree := (.branch false t13542 [(0,t13543),(2,t13544),(3,t13545),(5,t13546),(8,t13547)])
theorem t4396_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,5,4,0,2] [] [] t4396 = true := by
  dsimp only [t4396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13542_ok,t13543_ok,t13544_ok,t13545_ok,t13546_ok,t13547_ok]
  decide +kernel
def t4395 : CertTree := (.branch false t13536 [(0,t13537),(2,t13538),(3,t13539),(6,t13540),(8,t13541)])
theorem t4395_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,0,4,0,2] [] [] t4395 = true := by
  dsimp only [t4395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13536_ok,t13537_ok,t13538_ok,t13539_ok,t13540_ok,t13541_ok]
  decide +kernel
def t4394 : CertTree := (.branch false t13530 [(0,t13531),(2,t13532),(5,t13533),(6,t13534),(8,t13535)])
theorem t4394_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,0,4,0,2] [] [] t4394 = true := by
  dsimp only [t4394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13530_ok,t13531_ok,t13532_ok,t13533_ok,t13534_ok,t13535_ok]
  decide +kernel
def t4393 : CertTree := (.advance 1 3 t13529)
theorem t4393_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,0,4,0,2] [] [] t4393 = true := by
  dsimp only [t4393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13529_ok]
  decide +kernel
def t4392 : CertTree := (.advance 0 2 t13528)
theorem t4392_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,0,4,0,2] [] [] t4392 = true := by
  dsimp only [t4392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13528_ok]
  decide +kernel
def t4391 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t4391_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,4,0,2] [5] [] t4391 = true := by
  decide +kernel
def t1102 : CertTree := (.branch false t4391 [(0,t4392),(2,t4393),(3,t4394),(5,t4395),(6,t4396),(8,t4397)])
theorem t1102_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,4,0,2] [] [] t1102 = true := by
  dsimp only [t1102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4391_ok,t4392_ok,t4393_ok,t4394_ok,t4395_ok,t4396_ok,t4397_ok]
  decide +kernel
end Pure11L72
