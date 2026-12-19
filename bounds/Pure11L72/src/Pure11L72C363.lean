import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225709 : CertTree := (.conflictDup 4 6 7 10)
theorem t225709_ok : checkTreeNode 11 72 15 [6,3,0,10,1,14,4,8,5,2] [] [] t225709 = true := by
  decide +kernel
def t225708 : CertTree := (.conflictDup 1 3 6 9)
theorem t225708_ok : checkTreeNode 11 72 15 [6,3,14,10,1,0,4,8,5,2] [] [] t225708 = true := by
  decide +kernel
def t225707 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225707_ok : checkTreeNode 11 72 15 [6,3,0,10,1,0,4,8,5,2] [14] [] t225707 = true := by
  decide +kernel
def t225706 : CertTree := (.conflictDup 4 6 7 10)
theorem t225706_ok : checkTreeNode 11 72 15 [5,3,0,11,1,14,4,6,7,2] [] [] t225706 = true := by
  decide +kernel
def t225705 : CertTree := (.conflictDup 1 3 6 9)
theorem t225705_ok : checkTreeNode 11 72 15 [5,3,14,11,1,0,4,6,7,2] [] [] t225705 = true := by
  decide +kernel
def t225704 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225704_ok : checkTreeNode 11 72 15 [5,3,0,11,1,0,4,6,7,2] [14] [] t225704 = true := by
  decide +kernel
def t220100 : CertTree := (.branch false t225707 [(2,t225708),(5,t225709)])
theorem t220100_ok : checkTreeNode 11 72 14 [6,3,0,10,1,0,4,8,5,2] [] [] t220100 = true := by
  dsimp only [t220100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225707_ok,t225708_ok,t225709_ok]
  decide +kernel
def t220099 : CertTree := (.branch false t225704 [(2,t225705),(5,t225706)])
theorem t220099_ok : checkTreeNode 11 72 14 [5,3,0,11,1,0,4,6,7,2] [] [] t220099 = true := by
  dsimp only [t220099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225704_ok,t225705_ok,t225706_ok]
  decide +kernel
def t220098 : CertTree := (.conflictDup 5 7 7 9)
theorem t220098_ok : checkTreeNode 11 72 14 [5,3,6,0,1,13,4,7,10,2] [] [] t220098 = true := by
  decide +kernel
def t220097 : CertTree := (.conflictDup 2 4 7 10)
theorem t220097_ok : checkTreeNode 11 72 14 [5,3,6,13,1,0,4,7,10,2] [] [] t220097 = true := by
  decide +kernel
def t220096 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220096_ok : checkTreeNode 11 72 14 [5,3,6,0,1,0,4,7,10,2] [13] [] t220096 = true := by
  decide +kernel
def t220095 : CertTree := (.conflictDup 0 3 7 9)
theorem t220095_ok : checkTreeNode 11 72 14 [7,3,9,0,1,4,11,13,6,2] [] [] t220095 = true := by
  decide +kernel
def t220094 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t220094_ok : checkTreeNode 11 72 14 [7,3,9,13,1,4,11,0,6,2] [] [] t220094 = true := by
  decide +kernel
def t220093 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220093_ok : checkTreeNode 11 72 14 [7,3,9,0,1,4,11,0,6,2] [13] [] t220093 = true := by
  decide +kernel
def t220092 : CertTree := (.conflictDup 5 7 7 10)
theorem t220092_ok : checkTreeNode 11 72 14 [6,3,0,11,1,4,13,7,8,2] [] [] t220092 = true := by
  decide +kernel
def t220091 : CertTree := (.conflictDup 1 3 3 6)
theorem t220091_ok : checkTreeNode 11 72 14 [6,3,13,11,1,4,0,7,8,2] [] [] t220091 = true := by
  decide +kernel
def t220090 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t220090_ok : checkTreeNode 11 72 14 [6,3,0,11,1,4,0,7,8,2] [13] [] t220090 = true := by
  decide +kernel
def t207278 : CertTree := (.advance 7 9 t220100)
theorem t207278_ok : checkTreeNode 11 72 13 [6,3,0,10,1,0,4,8,5,2] [] [] t207278 = true := by
  dsimp only [t207278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220100_ok]
  decide +kernel
def t207277 : CertTree := (.advance 7 9 t220099)
theorem t207277_ok : checkTreeNode 11 72 13 [5,3,0,11,1,0,4,6,7,2] [] [] t207277 = true := by
  dsimp only [t207277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220099_ok]
  decide +kernel
def t207276 : CertTree := (.conflictDup 3 6 7 9)
theorem t207276_ok : checkTreeNode 11 72 13 [5,3,0,6,1,12,4,10,9,2] [] [] t207276 = true := by
  decide +kernel
def t207275 : CertTree := (.conflictDup 1 4 7 10)
theorem t207275_ok : checkTreeNode 11 72 13 [5,3,12,6,1,0,4,10,9,2] [] [] t207275 = true := by
  decide +kernel
def t207274 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207274_ok : checkTreeNode 11 72 13 [5,3,0,6,1,0,4,10,9,2] [12] [] t207274 = true := by
  decide +kernel
def t207273 : CertTree := (.branch false t220096 [(3,t220097),(5,t220098)])
theorem t207273_ok : checkTreeNode 11 72 13 [5,3,6,0,1,0,4,7,10,2] [] [] t207273 = true := by
  dsimp only [t207273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220096_ok,t220097_ok,t220098_ok]
  decide +kernel
def t207272 : CertTree := (.conflictDup 4 7 7 10)
theorem t207272_ok : checkTreeNode 11 72 13 [7,3,11,0,1,4,12,9,6,2] [] [] t207272 = true := by
  decide +kernel
def t207271 : CertTree := (.conflictDup 3 6 7 10)
theorem t207271_ok : checkTreeNode 11 72 13 [7,3,11,12,1,4,0,9,6,2] [] [] t207271 = true := by
  decide +kernel
def t207270 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207270_ok : checkTreeNode 11 72 13 [7,3,11,0,1,4,0,9,6,2] [12] [] t207270 = true := by
  decide +kernel
def t207269 : CertTree := (.branch false t220093 [(3,t220094),(7,t220095)])
theorem t207269_ok : checkTreeNode 11 72 13 [7,3,9,0,1,4,11,0,6,2] [] [] t207269 = true := by
  dsimp only [t207269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220093_ok,t220094_ok,t220095_ok]
  decide +kernel
def t207268 : CertTree := (.branch false t220090 [(2,t220091),(6,t220092)])
theorem t207268_ok : checkTreeNode 11 72 13 [6,3,0,11,1,4,0,7,8,2] [] [] t207268 = true := by
  dsimp only [t207268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220090_ok,t220091_ok,t220092_ok]
  decide +kernel
def t207267 : CertTree := (.conflictDup 4 7 7 10)
theorem t207267_ok : checkTreeNode 11 72 13 [6,3,11,0,1,4,12,7,8,2] [] [] t207267 = true := by
  decide +kernel
def t207266 : CertTree := (.conflictDup 3 6 7 10)
theorem t207266_ok : checkTreeNode 11 72 13 [6,3,11,12,1,4,0,7,8,2] [] [] t207266 = true := by
  decide +kernel
def t207265 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207265_ok : checkTreeNode 11 72 13 [6,3,11,0,1,4,0,7,8,2] [12] [] t207265 = true := by
  decide +kernel
def t207264 : CertTree := (.conflictDup 0 3 5 7)
theorem t207264_ok : checkTreeNode 11 72 13 [6,3,7,0,1,4,12,8,11,2] [] [] t207264 = true := by
  decide +kernel
def t207263 : CertTree := (.conflictDup 3 5 8 10)
theorem t207263_ok : checkTreeNode 11 72 13 [6,3,7,12,1,4,0,8,11,2] [] [] t207263 = true := by
  decide +kernel
def t207262 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207262_ok : checkTreeNode 11 72 13 [6,3,7,0,1,4,0,8,11,2] [12] [] t207262 = true := by
  decide +kernel
def t182794 : CertTree := (.advance 6 8 t207278)
theorem t182794_ok : checkTreeNode 11 72 12 [6,3,0,10,1,0,4,8,5,2] [] [] t182794 = true := by
  dsimp only [t182794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207278_ok]
  decide +kernel
def t182793 : CertTree := (.conflictDup 5 7 7 10)
theorem t182793_ok : checkTreeNode 11 72 12 [5,3,0,0,1,11,4,6,7,2] [] [] t182793 = true := by
  decide +kernel
def t182792 : CertTree := (.advance 3 5 t207277)
theorem t182792_ok : checkTreeNode 11 72 12 [5,3,0,11,1,0,4,6,7,2] [] [] t182792 = true := by
  dsimp only [t182792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207277_ok]
  decide +kernel
def t182791 : CertTree := (.conflictDup 0 3 6 10)
theorem t182791_ok : checkTreeNode 11 72 12 [5,3,11,0,1,0,4,6,7,2] [] [] t182791 = true := by
  decide +kernel
def t182790 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t182790_ok : checkTreeNode 11 72 12 [5,3,0,0,1,0,4,6,7,2] [11] [] t182790 = true := by
  decide +kernel
def t182789 : CertTree := (.branch false t207274 [(2,t207275),(5,t207276)])
theorem t182789_ok : checkTreeNode 11 72 12 [5,3,0,6,1,0,4,10,9,2] [] [] t182789 = true := by
  dsimp only [t182789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207274_ok,t207275_ok,t207276_ok]
  decide +kernel
def t182788 : CertTree := (.advance 8 10 t207273)
theorem t182788_ok : checkTreeNode 11 72 12 [5,3,6,0,1,0,4,7,10,2] [] [] t182788 = true := by
  dsimp only [t182788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207273_ok]
  decide +kernel
def t182787 : CertTree := (.conflictDup 5 7 7 9)
theorem t182787_ok : checkTreeNode 11 72 12 [7,3,0,0,1,4,11,9,6,2] [] [] t182787 = true := by
  decide +kernel
def t182786 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t182786_ok : checkTreeNode 11 72 12 [7,3,0,11,1,4,0,9,6,2] [] [] t182786 = true := by
  decide +kernel
def t182785 : CertTree := (.branch false t207270 [(3,t207271),(6,t207272)])
theorem t182785_ok : checkTreeNode 11 72 12 [7,3,11,0,1,4,0,9,6,2] [] [] t182785 = true := by
  dsimp only [t182785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207270_ok,t207271_ok,t207272_ok]
  decide +kernel
def t182784 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182784_ok : checkTreeNode 11 72 12 [7,3,0,0,1,4,0,9,6,2] [11] [] t182784 = true := by
  decide +kernel
def t182783 : CertTree := (.conflictDup 0 3 7 10)
theorem t182783_ok : checkTreeNode 11 72 12 [7,3,9,0,1,4,0,11,6,2] [] [] t182783 = true := by
  decide +kernel
def t182782 : CertTree := (.advance 1 3 t207269)
theorem t182782_ok : checkTreeNode 11 72 12 [7,3,9,0,1,4,11,0,6,2] [] [] t182782 = true := by
  dsimp only [t182782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207269_ok]
  decide +kernel
def t182781 : CertTree := (.conflictDup 1 3 3 5)
theorem t182781_ok : checkTreeNode 11 72 12 [7,3,9,11,1,4,0,0,6,2] [] [] t182781 = true := by
  decide +kernel
def t182780 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182780_ok : checkTreeNode 11 72 12 [7,3,9,0,1,4,0,0,6,2] [11] [] t182780 = true := by
  decide +kernel
def t182779 : CertTree := (.conflictDup 5 7 7 9)
theorem t182779_ok : checkTreeNode 11 72 12 [6,3,0,0,1,4,11,7,8,2] [] [] t182779 = true := by
  decide +kernel
def t182778 : CertTree := (.advance 3 5 t207268)
theorem t182778_ok : checkTreeNode 11 72 12 [6,3,0,11,1,4,0,7,8,2] [] [] t182778 = true := by
  dsimp only [t182778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207268_ok]
  decide +kernel
def t182777 : CertTree := (.branch false t207265 [(3,t207266),(6,t207267)])
theorem t182777_ok : checkTreeNode 11 72 12 [6,3,11,0,1,4,0,7,8,2] [] [] t182777 = true := by
  dsimp only [t182777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207265_ok,t207266_ok,t207267_ok]
  decide +kernel
def t182776 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182776_ok : checkTreeNode 11 72 12 [6,3,0,0,1,4,0,7,8,2] [11] [] t182776 = true := by
  decide +kernel
def t182775 : CertTree := (.branch false t207262 [(3,t207263),(6,t207264)])
theorem t182775_ok : checkTreeNode 11 72 12 [6,3,7,0,1,4,0,8,11,2] [] [] t182775 = true := by
  dsimp only [t182775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207262_ok,t207263_ok,t207264_ok]
  decide +kernel
def t182774 : CertTree := (.conflictDup 0 3 4 7)
theorem t182774_ok : checkTreeNode 11 72 12 [6,3,7,0,1,4,11,8,0,2] [] [] t182774 = true := by
  decide +kernel
def t182773 : CertTree := (.conflictDup 0 3 3 6)
theorem t182773_ok : checkTreeNode 11 72 12 [6,3,7,11,1,4,0,8,0,2] [] [] t182773 = true := by
  decide +kernel
def t182772 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182772_ok : checkTreeNode 11 72 12 [6,3,7,0,1,4,0,8,0,2] [11] [] t182772 = true := by
  decide +kernel
def t149810 : CertTree := (.conflictDup 0 3 7 10)
theorem t149810_ok : checkTreeNode 11 72 11 [8,3,6,0,1,0,4,10,5,2] [] [] t149810 = true := by
  decide +kernel
def t149809 : CertTree := (.conflictDup 0 2 4 6)
theorem t149809_ok : checkTreeNode 11 72 11 [8,3,6,0,1,10,4,0,5,2] [] [] t149809 = true := by
  decide +kernel
def t149808 : CertTree := (.conflictDup 0 2 3 5)
theorem t149808_ok : checkTreeNode 11 72 11 [8,3,6,10,1,0,4,0,5,2] [] [] t149808 = true := by
  decide +kernel
def t149807 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149807_ok : checkTreeNode 11 72 11 [8,3,6,0,1,0,4,0,5,2] [10] [] t149807 = true := by
  decide +kernel
def t149806 : CertTree := (.conflictDup 4 7 7 10)
theorem t149806_ok : checkTreeNode 11 72 11 [6,3,0,0,1,10,4,8,5,2] [] [] t149806 = true := by
  decide +kernel
def t149805 : CertTree := (.advance 3 5 t182794)
theorem t149805_ok : checkTreeNode 11 72 11 [6,3,0,10,1,0,4,8,5,2] [] [] t149805 = true := by
  dsimp only [t149805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182794_ok]
  decide +kernel
def t149804 : CertTree := (.conflictDup 1 3 7 9)
theorem t149804_ok : checkTreeNode 11 72 11 [6,3,10,0,1,0,4,8,5,2] [] [] t149804 = true := by
  decide +kernel
def t149803 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149803_ok : checkTreeNode 11 72 11 [6,3,0,0,1,0,4,8,5,2] [10] [] t149803 = true := by
  decide +kernel
def t149802 : CertTree := (.conflictDup 0 3 7 10)
theorem t149802_ok : checkTreeNode 11 72 11 [6,3,8,0,1,0,4,10,5,2] [] [] t149802 = true := by
  decide +kernel
def t149801 : CertTree := (.conflictDup 1 3 4 6)
theorem t149801_ok : checkTreeNode 11 72 11 [6,3,8,0,1,10,4,0,5,2] [] [] t149801 = true := by
  decide +kernel
def t149800 : CertTree := (.conflictDup 1 3 3 5)
theorem t149800_ok : checkTreeNode 11 72 11 [6,3,8,10,1,0,4,0,5,2] [] [] t149800 = true := by
  decide +kernel
def t149799 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149799_ok : checkTreeNode 11 72 11 [6,3,8,0,1,0,4,0,5,2] [10] [] t149799 = true := by
  decide +kernel
def t149798 : CertTree := (.branch false t182790 [(2,t182791),(3,t182792),(5,t182793)])
theorem t149798_ok : checkTreeNode 11 72 11 [5,3,0,0,1,0,4,6,7,2] [] [] t149798 = true := by
  dsimp only [t149798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182790_ok,t182791_ok,t182792_ok,t182793_ok]
  decide +kernel
def t149797 : CertTree := (.advance 8 10 t182789)
theorem t149797_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,4,10,9,2] [] [] t149797 = true := by
  dsimp only [t149797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182789_ok]
  decide +kernel
def t149796 : CertTree := (.conflictDup 4 6 8 10)
theorem t149796_ok : checkTreeNode 11 72 11 [5,3,0,6,1,10,4,0,9,2] [] [] t149796 = true := by
  decide +kernel
def t149795 : CertTree := (.dual 10000 [(833,p 0x2a520e4483143988),(834,p 0x1521071e398a)] [])
theorem t149795_ok : checkTreeNode 11 72 11 [5,3,10,6,1,0,4,0,9,2] [] [] t149795 = true := by
  decide +kernel
def t149794 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149794_ok : checkTreeNode 11 72 11 [5,3,0,6,1,0,4,0,9,2] [10] [] t149794 = true := by
  decide +kernel
def t149793 : CertTree := (.advance 6 8 t182788)
theorem t149793_ok : checkTreeNode 11 72 11 [5,3,6,0,1,0,4,7,10,2] [] [] t149793 = true := by
  dsimp only [t149793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182788_ok]
  decide +kernel
def t149792 : CertTree := (.conflictDup 4 6 6 8)
theorem t149792_ok : checkTreeNode 11 72 11 [5,3,6,0,1,10,4,7,0,2] [] [] t149792 = true := by
  decide +kernel
def t149791 : CertTree := (.conflictDup 3 5 6 8)
theorem t149791_ok : checkTreeNode 11 72 11 [5,3,6,10,1,0,4,7,0,2] [] [] t149791 = true := by
  decide +kernel
def t149790 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149790_ok : checkTreeNode 11 72 11 [5,3,6,0,1,0,4,7,0,2] [10] [] t149790 = true := by
  decide +kernel
def t149789 : CertTree := (.branch false t182784 [(2,t182785),(3,t182786),(6,t182787)])
theorem t149789_ok : checkTreeNode 11 72 11 [7,3,0,0,1,4,0,9,6,2] [] [] t149789 = true := by
  dsimp only [t149789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182784_ok,t182785_ok,t182786_ok,t182787_ok]
  decide +kernel
def t149788 : CertTree := (.branch false t182780 [(3,t182781),(6,t182782),(7,t182783)])
theorem t149788_ok : checkTreeNode 11 72 11 [7,3,9,0,1,4,0,0,6,2] [] [] t149788 = true := by
  dsimp only [t149788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182780_ok,t182781_ok,t182782_ok,t182783_ok]
  decide +kernel
def t149787 : CertTree := (.branch false t182776 [(2,t182777),(3,t182778),(6,t182779)])
theorem t149787_ok : checkTreeNode 11 72 11 [6,3,0,0,1,4,0,7,8,2] [] [] t149787 = true := by
  dsimp only [t149787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182776_ok,t182777_ok,t182778_ok,t182779_ok]
  decide +kernel
def t149786 : CertTree := (.conflictDup 0 3 7 9)
theorem t149786_ok : checkTreeNode 11 72 11 [6,3,8,0,1,4,0,7,10,2] [] [] t149786 = true := by
  decide +kernel
def t149785 : CertTree := (.conflictDup 0 3 6 8)
theorem t149785_ok : checkTreeNode 11 72 11 [6,3,8,0,1,4,10,7,0,2] [] [] t149785 = true := by
  decide +kernel
def t149784 : CertTree := (.conflictDup 1 3 3 5)
theorem t149784_ok : checkTreeNode 11 72 11 [6,3,8,10,1,4,0,7,0,2] [] [] t149784 = true := by
  decide +kernel
def t149783 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t149783_ok : checkTreeNode 11 72 11 [6,3,8,0,1,4,0,7,0,2] [10] [] t149783 = true := by
  decide +kernel
def t149782 : CertTree := (.branch false t182772 [(3,t182773),(6,t182774),(8,t182775)])
theorem t149782_ok : checkTreeNode 11 72 11 [6,3,7,0,1,4,0,8,0,2] [] [] t149782 = true := by
  dsimp only [t149782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182772_ok,t182773_ok,t182774_ok,t182775_ok]
  decide +kernel
def t110574 : CertTree := (.branch false t149807 [(3,t149808),(5,t149809),(7,t149810)])
theorem t110574_ok : checkTreeNode 11 72 10 [8,3,6,0,1,0,4,0,5,2] [] [] t110574 = true := by
  dsimp only [t110574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149807_ok,t149808_ok,t149809_ok,t149810_ok]
  decide +kernel
def t110573 : CertTree := (.branch false t149803 [(2,t149804),(3,t149805),(5,t149806)])
theorem t110573_ok : checkTreeNode 11 72 10 [6,3,0,0,1,0,4,8,5,2] [] [] t110573 = true := by
  dsimp only [t110573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149803_ok,t149804_ok,t149805_ok,t149806_ok]
  decide +kernel
def t110572 : CertTree := (.branch false t149799 [(3,t149800),(5,t149801),(7,t149802)])
theorem t110572_ok : checkTreeNode 11 72 10 [6,3,8,0,1,0,4,0,5,2] [] [] t110572 = true := by
  dsimp only [t110572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149799_ok,t149800_ok,t149801_ok,t149802_ok]
  decide +kernel
def t110571 : CertTree := (.advance 6 8 t149798)
theorem t110571_ok : checkTreeNode 11 72 10 [5,3,0,0,1,0,4,6,7,2] [] [] t110571 = true := by
  dsimp only [t110571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149798_ok]
  decide +kernel
def t110570 : CertTree := (.branch false t149794 [(2,t149795),(5,t149796),(7,t149797)])
theorem t110570_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,4,0,9,2] [] [] t110570 = true := by
  dsimp only [t110570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149794_ok,t149795_ok,t149796_ok,t149797_ok]
  decide +kernel
def t110569 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t110569_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,4,9,0,2] [] [] t110569 = true := by
  decide +kernel
def t110568 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(3333,p 0x4a52)] [])
theorem t110568_ok : checkTreeNode 11 72 10 [5,3,0,6,1,9,4,0,0,2] [] [] t110568 = true := by
  decide +kernel
def t110567 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t110567_ok : checkTreeNode 11 72 10 [5,3,9,6,1,0,4,0,0,2] [] [] t110567 = true := by
  decide +kernel
def t110566 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110566_ok : checkTreeNode 11 72 10 [5,3,0,6,1,0,4,0,0,2] [9] [] t110566 = true := by
  decide +kernel
def t110565 : CertTree := (.branch false t149790 [(3,t149791),(5,t149792),(8,t149793)])
theorem t110565_ok : checkTreeNode 11 72 10 [5,3,6,0,1,0,4,7,0,2] [] [] t110565 = true := by
  dsimp only [t110565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149790_ok,t149791_ok,t149792_ok,t149793_ok]
  decide +kernel
def t110564 : CertTree := (.advance 0 2 t149789)
theorem t110564_ok : checkTreeNode 11 72 10 [7,3,0,0,1,4,0,9,6,2] [] [] t110564 = true := by
  dsimp only [t110564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149789_ok]
  decide +kernel
def t110563 : CertTree := (.dual 10001 [(1667,p 0x54841c58e18c4),(3333,p 0x842058e18c4)] [])
theorem t110563_ok : checkTreeNode 11 72 10 [7,3,0,0,1,4,9,0,6,2] [] [] t110563 = true := by
  decide +kernel
def t110562 : CertTree := (.conflictDup 0 2 3 5)
theorem t110562_ok : checkTreeNode 11 72 10 [7,3,0,9,1,4,0,0,6,2] [] [] t110562 = true := by
  decide +kernel
def t110561 : CertTree := (.advance 0 2 t149788)
theorem t110561_ok : checkTreeNode 11 72 10 [7,3,9,0,1,4,0,0,6,2] [] [] t110561 = true := by
  dsimp only [t110561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149788_ok]
  decide +kernel
def t110560 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110560_ok : checkTreeNode 11 72 10 [7,3,0,0,1,4,0,0,6,2] [9] [] t110560 = true := by
  decide +kernel
def t110559 : CertTree := (.advance 8 10 t149787)
theorem t110559_ok : checkTreeNode 11 72 10 [6,3,0,0,1,4,0,7,8,2] [] [] t110559 = true := by
  dsimp only [t110559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149787_ok]
  decide +kernel
def t110558 : CertTree := (.branch false t149783 [(3,t149784),(6,t149785),(8,t149786)])
theorem t110558_ok : checkTreeNode 11 72 10 [6,3,8,0,1,4,0,7,0,2] [] [] t110558 = true := by
  dsimp only [t110558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149783_ok,t149784_ok,t149785_ok,t149786_ok]
  decide +kernel
def t110557 : CertTree := (.advance 1 3 t149782)
theorem t110557_ok : checkTreeNode 11 72 10 [6,3,7,0,1,4,0,8,0,2] [] [] t110557 = true := by
  dsimp only [t110557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149782_ok]
  decide +kernel
def t70853 : CertTree := (.dual 10001 [(667,p 0x890628d14830a410b),(666,p 0x78e628b14830a4107),(1334,p 0x68c6287),(666,p 0x3)] [])
theorem t70853_ok : checkTreeNode 11 72 9 [0,3,6,0,1,0,4,8,5,2] [] [] t70853 = true := by
  decide +kernel
def t70852 : CertTree := (.conflictDup 1 3 4 6)
theorem t70852_ok : checkTreeNode 11 72 9 [0,3,6,0,1,8,4,0,5,2] [] [] t70852 = true := by
  decide +kernel
def t70851 : CertTree := (.conflictDup 1 3 3 5)
theorem t70851_ok : checkTreeNode 11 72 9 [0,3,6,8,1,0,4,0,5,2] [] [] t70851 = true := by
  decide +kernel
def t70850 : CertTree := (.advance 1 3 t110574)
theorem t70850_ok : checkTreeNode 11 72 9 [8,3,6,0,1,0,4,0,5,2] [] [] t70850 = true := by
  dsimp only [t70850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110574_ok]
  decide +kernel
def t70849 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t70849_ok : checkTreeNode 11 72 9 [0,3,6,0,1,0,4,0,5,2] [8] [] t70849 = true := by
  decide +kernel
def t70848 : CertTree := (.advance 0 2 t110573)
theorem t70848_ok : checkTreeNode 11 72 9 [6,3,0,0,1,0,4,8,5,2] [] [] t70848 = true := by
  dsimp only [t70848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110573_ok]
  decide +kernel
def t70847 : CertTree := (.conflictDup 0 2 4 6)
theorem t70847_ok : checkTreeNode 11 72 9 [6,3,0,0,1,8,4,0,5,2] [] [] t70847 = true := by
  decide +kernel
def t70846 : CertTree := (.conflictDup 0 2 3 5)
theorem t70846_ok : checkTreeNode 11 72 9 [6,3,0,8,1,0,4,0,5,2] [] [] t70846 = true := by
  decide +kernel
def t70845 : CertTree := (.advance 0 2 t110572)
theorem t70845_ok : checkTreeNode 11 72 9 [6,3,8,0,1,0,4,0,5,2] [] [] t70845 = true := by
  dsimp only [t70845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110572_ok]
  decide +kernel
def t70844 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70844_ok : checkTreeNode 11 72 9 [6,3,0,0,1,0,4,0,5,2] [8] [] t70844 = true := by
  decide +kernel
def t70843 : CertTree := (.advance 8 10 t110571)
theorem t70843_ok : checkTreeNode 11 72 9 [5,3,0,0,1,0,4,6,7,2] [] [] t70843 = true := by
  dsimp only [t70843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110571_ok]
  decide +kernel
def t70842 : CertTree := (.branch false t110566 [(2,t110567),(5,t110568),(7,t110569),(8,t110570)])
theorem t70842_ok : checkTreeNode 11 72 9 [5,3,0,6,1,0,4,0,0,2] [] [] t70842 = true := by
  dsimp only [t70842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110566_ok,t110567_ok,t110568_ok,t110569_ok,t110570_ok]
  decide +kernel
def t70841 : CertTree := (.advance 1 3 t110565)
theorem t70841_ok : checkTreeNode 11 72 9 [5,3,6,0,1,0,4,7,0,2] [] [] t70841 = true := by
  dsimp only [t70841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110565_ok]
  decide +kernel
def t70840 : CertTree := (.branch false t110560 [(2,t110561),(3,t110562),(6,t110563),(7,t110564)])
theorem t70840_ok : checkTreeNode 11 72 9 [7,3,0,0,1,4,0,0,6,2] [] [] t70840 = true := by
  dsimp only [t70840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110560_ok,t110561_ok,t110562_ok,t110563_ok,t110564_ok]
  decide +kernel
def t70839 : CertTree := (.conflictDup 0 2 8 10)
theorem t70839_ok : checkTreeNode 11 72 9 [7,3,0,0,1,4,0,6,8,2] [] [] t70839 = true := by
  decide +kernel
def t70838 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t70838_ok : checkTreeNode 11 72 9 [7,3,0,0,1,4,8,6,0,2] [] [] t70838 = true := by
  decide +kernel
def t70837 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t70837_ok : checkTreeNode 11 72 9 [7,3,0,8,1,4,0,6,0,2] [] [] t70837 = true := by
  decide +kernel
def t70836 : CertTree := (.dual 9998 [(769,p 0x54a4a0a94730a39478c41862083102),(1154,p 0x5252)] [])
theorem t70836_ok : checkTreeNode 11 72 9 [7,3,8,0,1,4,0,6,0,2] [] [] t70836 = true := by
  decide +kernel
def t70835 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70835_ok : checkTreeNode 11 72 9 [7,3,0,0,1,4,0,6,0,2] [8] [] t70835 = true := by
  decide +kernel
def t70834 : CertTree := (.advance 0 2 t110559)
theorem t70834_ok : checkTreeNode 11 72 9 [6,3,0,0,1,4,0,7,8,2] [] [] t70834 = true := by
  dsimp only [t70834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110559_ok]
  decide +kernel
def t70833 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t70833_ok : checkTreeNode 11 72 9 [6,3,0,0,1,4,8,7,0,2] [] [] t70833 = true := by
  decide +kernel
def t70832 : CertTree := (.conflictDup 0 2 3 5)
theorem t70832_ok : checkTreeNode 11 72 9 [6,3,0,8,1,4,0,7,0,2] [] [] t70832 = true := by
  decide +kernel
def t70831 : CertTree := (.advance 0 2 t110558)
theorem t70831_ok : checkTreeNode 11 72 9 [6,3,8,0,1,4,0,7,0,2] [] [] t70831 = true := by
  dsimp only [t70831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110558_ok]
  decide +kernel
def t70830 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70830_ok : checkTreeNode 11 72 9 [6,3,0,0,1,4,0,7,0,2] [8] [] t70830 = true := by
  decide +kernel
def t70829 : CertTree := (.conflictDup 1 3 8 10)
theorem t70829_ok : checkTreeNode 11 72 9 [6,3,7,0,1,4,0,0,8,2] [] [] t70829 = true := by
  decide +kernel
def t70828 : CertTree := (.advance 0 2 t110557)
theorem t70828_ok : checkTreeNode 11 72 9 [6,3,7,0,1,4,0,8,0,2] [] [] t70828 = true := by
  dsimp only [t70828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110557_ok]
  decide +kernel
def t70827 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t70827_ok : checkTreeNode 11 72 9 [6,3,7,0,1,4,8,0,0,2] [] [] t70827 = true := by
  decide +kernel
def t70826 : CertTree := (.conflictDup 0 2 3 5)
theorem t70826_ok : checkTreeNode 11 72 9 [6,3,7,8,1,4,0,0,0,2] [] [] t70826 = true := by
  decide +kernel
def t70825 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t70825_ok : checkTreeNode 11 72 9 [6,3,7,0,1,4,0,0,0,2] [8] [] t70825 = true := by
  decide +kernel
def t38878 : CertTree := (.branch false t70849 [(0,t70850),(3,t70851),(5,t70852),(7,t70853)])
theorem t38878_ok : checkTreeNode 11 72 8 [0,3,6,0,1,0,4,0,5,2] [] [] t38878 = true := by
  dsimp only [t38878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70849_ok,t70850_ok,t70851_ok,t70852_ok,t70853_ok]
  decide +kernel
def t38877 : CertTree := (.branch false t70844 [(2,t70845),(3,t70846),(5,t70847),(7,t70848)])
theorem t38877_ok : checkTreeNode 11 72 8 [6,3,0,0,1,0,4,0,5,2] [] [] t38877 = true := by
  dsimp only [t38877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70844_ok,t70845_ok,t70846_ok,t70847_ok,t70848_ok]
  decide +kernel
def t38876 : CertTree := (.conflictDup 0 2 8 10)
theorem t38876_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,4,0,7,2] [] [] t38876 = true := by
  decide +kernel
def t38875 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38875_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,4,7,0,2] [] [] t38875 = true := by
  decide +kernel
def t38874 : CertTree := (.conflictDup 1 3 4 6)
theorem t38874_ok : checkTreeNode 11 72 8 [6,3,5,0,1,7,4,0,0,2] [] [] t38874 = true := by
  decide +kernel
def t38873 : CertTree := (.conflictDup 1 3 3 5)
theorem t38873_ok : checkTreeNode 11 72 8 [6,3,5,7,1,0,4,0,0,2] [] [] t38873 = true := by
  decide +kernel
def t38872 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38872_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,4,0,0,2] [7] [] t38872 = true := by
  decide +kernel
def t38871 : CertTree := (.advance 0 2 t70843)
theorem t38871_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,4,6,7,2] [] [] t38871 = true := by
  dsimp only [t38871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70843_ok]
  decide +kernel
def t38870 : CertTree := (.conflictDup 0 2 4 6)
theorem t38870_ok : checkTreeNode 11 72 8 [5,3,0,0,1,7,4,6,0,2] [] [] t38870 = true := by
  decide +kernel
def t38869 : CertTree := (.conflictDup 0 2 3 5)
theorem t38869_ok : checkTreeNode 11 72 8 [5,3,0,7,1,0,4,6,0,2] [] [] t38869 = true := by
  decide +kernel
def t38868 : CertTree := (.conflictDup 1 3 6 8)
theorem t38868_ok : checkTreeNode 11 72 8 [5,3,7,0,1,0,4,6,0,2] [] [] t38868 = true := by
  decide +kernel
def t38867 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t38867_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,4,6,0,2] [7] [] t38867 = true := by
  decide +kernel
def t38866 : CertTree := (.advance 0 2 t70842)
theorem t38866_ok : checkTreeNode 11 72 8 [5,3,0,6,1,0,4,0,0,2] [] [] t38866 = true := by
  dsimp only [t38866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70842_ok]
  decide +kernel
def t38865 : CertTree := (.conflictDup 1 3 8 10)
theorem t38865_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,4,0,7,2] [] [] t38865 = true := by
  decide +kernel
def t38864 : CertTree := (.advance 0 2 t70841)
theorem t38864_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,4,7,0,2] [] [] t38864 = true := by
  dsimp only [t38864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70841_ok]
  decide +kernel
def t38863 : CertTree := (.conflictDup 0 2 4 6)
theorem t38863_ok : checkTreeNode 11 72 8 [5,3,6,0,1,7,4,0,0,2] [] [] t38863 = true := by
  decide +kernel
def t38862 : CertTree := (.conflictDup 0 2 3 5)
theorem t38862_ok : checkTreeNode 11 72 8 [5,3,6,7,1,0,4,0,0,2] [] [] t38862 = true := by
  decide +kernel
def t38861 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38861_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,4,0,0,2] [7] [] t38861 = true := by
  decide +kernel
def t38860 : CertTree := (.dual 13 [(1,p 0x2a51cc28e51e68c310d),(1,p 0x63183)] [])
theorem t38860_ok : checkTreeNode 11 72 8 [0,3,0,0,1,4,0,7,6,2] [] [] t38860 = true := by
  decide +kernel
def t38859 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t38859_ok : checkTreeNode 11 72 8 [0,3,0,0,1,4,7,0,6,2] [] [] t38859 = true := by
  decide +kernel
def t38858 : CertTree := (.conflictDup 3 5 8 10)
theorem t38858_ok : checkTreeNode 11 72 8 [0,3,0,7,1,4,0,0,6,2] [] [] t38858 = true := by
  decide +kernel
def t38857 : CertTree := (.dual 10003 [(698,p 0x55528e614728f18830c410b),(116,p 0x5531ce60e728d18830a4107),(349,p 0x151ce70a4205),(5465,p 0x3)] [])
theorem t38857_ok : checkTreeNode 11 72 8 [0,3,7,0,1,4,0,0,6,2] [] [] t38857 = true := by
  decide +kernel
def t38856 : CertTree := (.advance 8 10 t70840)
theorem t38856_ok : checkTreeNode 11 72 8 [7,3,0,0,1,4,0,0,6,2] [] [] t38856 = true := by
  dsimp only [t38856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70840_ok]
  decide +kernel
def t38855 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t38855_ok : checkTreeNode 11 72 8 [0,3,0,0,1,4,0,0,6,2] [7] [] t38855 = true := by
  decide +kernel
def t38854 : CertTree := (.dual 13 [(1,p 0x2a51cc28e51e68c310d),(1,p 0x63183)] [])
theorem t38854_ok : checkTreeNode 11 72 8 [0,3,0,0,1,4,0,6,7,2] [] [] t38854 = true := by
  decide +kernel
def t38853 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t38853_ok : checkTreeNode 11 72 8 [0,3,0,0,1,4,7,6,0,2] [] [] t38853 = true := by
  decide +kernel
def t38852 : CertTree := (.dual 11 [(1,p 0xa94941520e610728839068c310b),(1,p 0x29290e7385),(3,p 0x129483)] [])
theorem t38852_ok : checkTreeNode 11 72 8 [0,3,0,7,1,4,0,6,0,2] [] [] t38852 = true := by
  decide +kernel
def t38851 : CertTree := (.dual 9999 [(571,p 0xa94941528e614728f18830c410d),(858,p 0x1529281e39cc1ce50c4207),(285,p 0x149485),(286,p 0x129485),(2857,p 0x3)] [])
theorem t38851_ok : checkTreeNode 11 72 8 [0,3,7,0,1,4,0,6,0,2] [] [] t38851 = true := by
  decide +kernel
def t38850 : CertTree := (.branch false t70835 [(2,t70836),(3,t70837),(6,t70838),(8,t70839)])
theorem t38850_ok : checkTreeNode 11 72 8 [7,3,0,0,1,4,0,6,0,2] [] [] t38850 = true := by
  dsimp only [t38850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70835_ok,t70836_ok,t70837_ok,t70838_ok,t70839_ok]
  decide +kernel
def t38849 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t38849_ok : checkTreeNode 11 72 8 [0,3,0,0,1,4,0,6,0,2] [7] [] t38849 = true := by
  decide +kernel
def t38848 : CertTree := (.conflictDup 0 2 8 10)
theorem t38848_ok : checkTreeNode 11 72 8 [6,3,0,0,1,4,0,0,7,2] [] [] t38848 = true := by
  decide +kernel
def t38847 : CertTree := (.branch false t70830 [(2,t70831),(3,t70832),(6,t70833),(8,t70834)])
theorem t38847_ok : checkTreeNode 11 72 8 [6,3,0,0,1,4,0,7,0,2] [] [] t38847 = true := by
  dsimp only [t38847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70830_ok,t70831_ok,t70832_ok,t70833_ok,t70834_ok]
  decide +kernel
def t38846 : CertTree := (.dual 9998 [(526,p 0xaaa520e29061482913c618830c2),(1053,p 0x2a990838b1c318818c2),(1579,p 0x4a52)] [])
theorem t38846_ok : checkTreeNode 11 72 8 [6,3,0,0,1,4,7,0,0,2] [] [] t38846 = true := by
  decide +kernel
def t38845 : CertTree := (.dual 10000 [(769,p 0xaaaa90730839441c834618830c2),(385,p 0x1544739c20c6),(1923,p 0xaa239ce),(385,p 0x2a4210)] [])
theorem t38845_ok : checkTreeNode 11 72 8 [6,3,0,7,1,4,0,0,0,2] [] [] t38845 = true := by
  decide +kernel
def t38844 : CertTree := (.branch false t70825 [(3,t70826),(6,t70827),(7,t70828),(8,t70829)])
theorem t38844_ok : checkTreeNode 11 72 8 [6,3,7,0,1,4,0,0,0,2] [] [] t38844 = true := by
  dsimp only [t38844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70825_ok,t70826_ok,t70827_ok,t70828_ok,t70829_ok]
  decide +kernel
def t38843 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t38843_ok : checkTreeNode 11 72 8 [6,3,0,0,1,4,0,0,0,2] [7] [] t38843 = true := by
  decide +kernel
def t18698 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t18698_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,4,6,5,2] [] [] t18698 = true := by
  decide +kernel
def t18697 : CertTree := (.conflictDup 4 6 8 10)
theorem t18697_ok : checkTreeNode 11 72 7 [0,3,0,0,1,6,4,0,5,2] [] [] t18697 = true := by
  decide +kernel
def t18696 : CertTree := (.conflictDup 3 5 8 10)
theorem t18696_ok : checkTreeNode 11 72 7 [0,3,0,6,1,0,4,0,5,2] [] [] t18696 = true := by
  decide +kernel
def t18695 : CertTree := (.advance 8 10 t38878)
theorem t18695_ok : checkTreeNode 11 72 7 [0,3,6,0,1,0,4,0,5,2] [] [] t18695 = true := by
  dsimp only [t18695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38878_ok]
  decide +kernel
def t18694 : CertTree := (.advance 8 10 t38877)
theorem t18694_ok : checkTreeNode 11 72 7 [6,3,0,0,1,0,4,0,5,2] [] [] t18694 = true := by
  dsimp only [t18694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38877_ok]
  decide +kernel
def t18693 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18693_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,4,0,5,2] [6] [] t18693 = true := by
  decide +kernel
def t18692 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t18692_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,4,5,6,2] [] [] t18692 = true := by
  decide +kernel
def t18691 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t18691_ok : checkTreeNode 11 72 7 [0,3,0,0,1,6,4,5,0,2] [] [] t18691 = true := by
  decide +kernel
def t18690 : CertTree := (.dual 10000 [(217,p 0xa94940a49ca90628731068a310b),(870,p 0xa94940a49c890628731058a310b),(652,p 0x29290c6305),(870,p 0x149485)] [])
theorem t18690_ok : checkTreeNode 11 72 7 [0,3,0,6,1,0,4,5,0,2] [] [] t18690 = true := by
  decide +kernel
def t18689 : CertTree := (.conflictDup 1 3 6 8)
theorem t18689_ok : checkTreeNode 11 72 7 [0,3,6,0,1,0,4,5,0,2] [] [] t18689 = true := by
  decide +kernel
def t18688 : CertTree := (.conflictDup 0 2 6 8)
theorem t18688_ok : checkTreeNode 11 72 7 [6,3,0,0,1,0,4,5,0,2] [] [] t18688 = true := by
  decide +kernel
def t18687 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18687_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,4,5,0,2] [6] [] t18687 = true := by
  decide +kernel
def t18686 : CertTree := (.conflictDup 1 3 8 10)
theorem t18686_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,4,0,6,2] [] [] t18686 = true := by
  decide +kernel
def t18685 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t18685_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,4,6,0,2] [] [] t18685 = true := by
  decide +kernel
def t18684 : CertTree := (.dual 9998 [(714,p 0xaaa520e290614828f1c830c410d),(1429,p 0xa908405)] [])
theorem t18684_ok : checkTreeNode 11 72 7 [0,3,5,0,1,6,4,0,0,2] [] [] t18684 = true := by
  decide +kernel
def t18683 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t18683_ok : checkTreeNode 11 72 7 [0,3,5,6,1,0,4,0,0,2] [] [] t18683 = true := by
  decide +kernel
def t18682 : CertTree := (.branch false t38872 [(3,t38873),(5,t38874),(7,t38875),(8,t38876)])
theorem t18682_ok : checkTreeNode 11 72 7 [6,3,5,0,1,0,4,0,0,2] [] [] t18682 = true := by
  dsimp only [t18682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38872_ok,t38873_ok,t38874_ok,t38875_ok,t38876_ok]
  decide +kernel
def t18681 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18681_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,4,0,0,2] [6] [] t18681 = true := by
  decide +kernel
def t18680 : CertTree := (.conflictDup 0 2 8 10)
theorem t18680_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,4,0,6,2] [] [] t18680 = true := by
  decide +kernel
def t18679 : CertTree := (.branch false t38867 [(2,t38868),(3,t38869),(5,t38870),(8,t38871)])
theorem t18679_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,4,6,0,2] [] [] t18679 = true := by
  dsimp only [t18679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38867_ok,t38868_ok,t38869_ok,t38870_ok,t38871_ok]
  decide +kernel
def t18678 : CertTree := (.dual 2 [(1,p 0x1544841c58e18c4)] [])
theorem t18678_ok : checkTreeNode 11 72 7 [5,3,0,0,1,6,4,0,0,2] [] [] t18678 = true := by
  decide +kernel
def t18677 : CertTree := (.advance 3 5 t38866)
theorem t18677_ok : checkTreeNode 11 72 7 [5,3,0,6,1,0,4,0,0,2] [] [] t18677 = true := by
  dsimp only [t18677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38866_ok]
  decide +kernel
def t18676 : CertTree := (.branch false t38861 [(3,t38862),(5,t38863),(7,t38864),(8,t38865)])
theorem t18676_ok : checkTreeNode 11 72 7 [5,3,6,0,1,0,4,0,0,2] [] [] t18676 = true := by
  dsimp only [t18676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38861_ok,t38862_ok,t38863_ok,t38864_ok,t38865_ok]
  decide +kernel
def t18675 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18675_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,4,0,0,2] [6] [] t18675 = true := by
  decide +kernel
def t18674 : CertTree := (.branch false t38855 [(0,t38856),(2,t38857),(3,t38858),(6,t38859),(7,t38860)])
theorem t18674_ok : checkTreeNode 11 72 7 [0,3,0,0,1,4,0,0,6,2] [] [] t18674 = true := by
  dsimp only [t18674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38855_ok,t38856_ok,t38857_ok,t38858_ok,t38859_ok,t38860_ok]
  decide +kernel
def t18673 : CertTree := (.branch false t38849 [(0,t38850),(2,t38851),(3,t38852),(6,t38853),(8,t38854)])
theorem t18673_ok : checkTreeNode 11 72 7 [0,3,0,0,1,4,0,6,0,2] [] [] t18673 = true := by
  dsimp only [t18673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38849_ok,t38850_ok,t38851_ok,t38852_ok,t38853_ok,t38854_ok]
  decide +kernel
def t18672 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t18672_ok : checkTreeNode 11 72 7 [0,3,0,0,1,4,6,0,0,2] [] [] t18672 = true := by
  decide +kernel
def t18671 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t18671_ok : checkTreeNode 11 72 7 [0,3,0,6,1,4,0,0,0,2] [] [] t18671 = true := by
  decide +kernel
def t18670 : CertTree := (.dual 9998 [(714,p 0x1555528e614728f1c830c410d),(1429,p 0xa908405)] [])
theorem t18670_ok : checkTreeNode 11 72 7 [0,3,6,0,1,4,0,0,0,2] [] [] t18670 = true := by
  decide +kernel
def t18669 : CertTree := (.branch false t38843 [(2,t38844),(3,t38845),(6,t38846),(7,t38847),(8,t38848)])
theorem t18669_ok : checkTreeNode 11 72 7 [6,3,0,0,1,4,0,0,0,2] [] [] t18669 = true := by
  dsimp only [t18669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38843_ok,t38844_ok,t38845_ok,t38846_ok,t38847_ok,t38848_ok]
  decide +kernel
def t18668 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e68a310b),(2,p 0x2aaaa41cc1ce51a5883109),(2,p 0x1554f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t18668_ok : checkTreeNode 11 72 7 [0,3,0,0,1,4,0,0,0,2] [6] [] t18668 = true := by
  decide +kernel
def t6800 : CertTree := (.branch false t18693 [(0,t18694),(2,t18695),(3,t18696),(5,t18697),(7,t18698)])
theorem t6800_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,4,0,5,2] [] [] t6800 = true := by
  dsimp only [t6800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18693_ok,t18694_ok,t18695_ok,t18696_ok,t18697_ok,t18698_ok]
  decide +kernel
def t6799 : CertTree := (.branch false t18687 [(0,t18688),(2,t18689),(3,t18690),(5,t18691),(8,t18692)])
theorem t6799_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,4,5,0,2] [] [] t6799 = true := by
  dsimp only [t6799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18687_ok,t18688_ok,t18689_ok,t18690_ok,t18691_ok,t18692_ok]
  decide +kernel
def t6798 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t6798_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,4,0,0,2] [] [] t6798 = true := by
  decide +kernel
def t6797 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t6797_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,4,0,0,2] [] [] t6797 = true := by
  decide +kernel
def t6796 : CertTree := (.branch false t18681 [(0,t18682),(3,t18683),(5,t18684),(7,t18685),(8,t18686)])
theorem t6796_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,4,0,0,2] [] [] t6796 = true := by
  dsimp only [t6796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18681_ok,t18682_ok,t18683_ok,t18684_ok,t18685_ok,t18686_ok]
  decide +kernel
def t6795 : CertTree := (.branch false t18675 [(2,t18676),(3,t18677),(5,t18678),(7,t18679),(8,t18680)])
theorem t6795_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,4,0,0,2] [] [] t6795 = true := by
  dsimp only [t6795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18675_ok,t18676_ok,t18677_ok,t18678_ok,t18679_ok,t18680_ok]
  decide +kernel
def t6794 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t6794_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,4,0,0,2] [5] [] t6794 = true := by
  decide +kernel
def t6793 : CertTree := (.branch false t18668 [(0,t18669),(2,t18670),(3,t18671),(6,t18672),(7,t18673),(8,t18674)])
theorem t6793_ok : checkTreeNode 11 72 6 [0,3,0,0,1,4,0,0,0,2] [] [] t6793 = true := by
  dsimp only [t6793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18668_ok,t18669_ok,t18670_ok,t18671_ok,t18672_ok,t18673_ok,t18674_ok]
  decide +kernel
def t1938 : CertTree := (.branch false t6794 [(0,t6795),(2,t6796),(3,t6797),(5,t6798),(7,t6799),(8,t6800)])
theorem t1938_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,4,0,0,2] [] [] t1938 = true := by
  dsimp only [t1938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6794_ok,t6795_ok,t6796_ok,t6797_ok,t6798_ok,t6799_ok,t6800_ok]
  decide +kernel
def t1937 : CertTree := (.advance 4 6 t6793)
theorem t1937_ok : checkTreeNode 11 72 5 [0,3,0,0,1,4,0,0,0,2] [] [] t1937 = true := by
  dsimp only [t1937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6793_ok]
  decide +kernel
end Pure11L72
