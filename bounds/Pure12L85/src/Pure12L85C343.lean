import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205771 : CertTree := (.conflictDup 4 7 8 10)
theorem t205771_ok : checkTreeNode 12 85 15 [1,5,0,8,14,4,3,10,12,9,2] [] [] t205771 = true := by
  decide +kernel
def t205770 : CertTree := (.conflictDup 2 4 7 9)
theorem t205770_ok : checkTreeNode 12 85 15 [1,5,14,8,0,4,3,10,12,9,2] [] [] t205770 = true := by
  decide +kernel
def t205769 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205769_ok : checkTreeNode 12 85 15 [1,5,0,8,0,4,3,10,12,9,2] [14] [] t205769 = true := by
  decide +kernel
def t195812 : CertTree := (.conflictDup 3 7 7 10)
theorem t195812_ok : checkTreeNode 12 85 14 [1,5,0,12,11,4,3,13,9,8,2] [] [] t195812 = true := by
  decide +kernel
def t195811 : CertTree := (.conflictDup 0 3 8 11)
theorem t195811_ok : checkTreeNode 12 85 14 [1,5,13,12,11,4,3,0,9,8,2] [] [] t195811 = true := by
  decide +kernel
def t195810 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195810_ok : checkTreeNode 12 85 14 [1,5,0,12,11,4,3,0,9,8,2] [13] [] t195810 = true := by
  decide +kernel
def t195809 : CertTree := (.conflictDup 3 5 8 11)
theorem t195809_ok : checkTreeNode 12 85 14 [1,5,0,9,13,4,3,11,12,8,2] [] [] t195809 = true := by
  decide +kernel
def t195808 : CertTree := (.conflictDup 2 4 8 11)
theorem t195808_ok : checkTreeNode 12 85 14 [1,5,13,9,0,4,3,11,12,8,2] [] [] t195808 = true := by
  decide +kernel
def t195807 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195807_ok : checkTreeNode 12 85 14 [1,5,0,9,0,4,3,11,12,8,2] [13] [] t195807 = true := by
  decide +kernel
def t195806 : CertTree := (.conflictDup 3 5 8 10)
theorem t195806_ok : checkTreeNode 12 85 14 [1,5,0,9,12,4,3,11,13,8,2] [] [] t195806 = true := by
  decide +kernel
def t195805 : CertTree := (.conflictDup 1 3 5 8)
theorem t195805_ok : checkTreeNode 12 85 14 [1,5,13,9,12,4,3,11,0,8,2] [] [] t195805 = true := by
  decide +kernel
def t195804 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195804_ok : checkTreeNode 12 85 14 [1,5,0,9,12,4,3,11,0,8,2] [13] [] t195804 = true := by
  decide +kernel
def t195803 : CertTree := (.conflictDup 1 4 7 9)
theorem t195803_ok : checkTreeNode 12 85 14 [1,5,11,9,0,4,3,12,13,8,2] [] [] t195803 = true := by
  decide +kernel
def t195802 : CertTree := (.conflictDup 2 4 4 7)
theorem t195802_ok : checkTreeNode 12 85 14 [1,5,11,9,13,4,3,12,0,8,2] [] [] t195802 = true := by
  decide +kernel
def t195801 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195801_ok : checkTreeNode 12 85 14 [1,5,11,9,0,4,3,12,0,8,2] [13] [] t195801 = true := by
  decide +kernel
def t195800 : CertTree := (.conflictDup 0 3 6 8)
theorem t195800_ok : checkTreeNode 12 85 14 [1,5,10,12,0,4,3,13,8,9,2] [] [] t195800 = true := by
  decide +kernel
def t195799 : CertTree := (.conflictDup 4 6 8 10)
theorem t195799_ok : checkTreeNode 12 85 14 [1,5,10,12,13,4,3,0,8,9,2] [] [] t195799 = true := by
  decide +kernel
def t195798 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195798_ok : checkTreeNode 12 85 14 [1,5,10,12,0,4,3,0,8,9,2] [13] [] t195798 = true := by
  decide +kernel
def t195797 : CertTree := (.conflictDup 0 4 6 9)
theorem t195797_ok : checkTreeNode 12 85 14 [1,5,12,8,0,4,3,13,10,9,2] [] [] t195797 = true := by
  decide +kernel
def t195796 : CertTree := (.conflictDup 3 5 8 11)
theorem t195796_ok : checkTreeNode 12 85 14 [1,5,12,8,13,4,3,0,10,9,2] [] [] t195796 = true := by
  decide +kernel
def t195795 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195795_ok : checkTreeNode 12 85 14 [1,5,12,8,0,4,3,0,10,9,2] [13] [] t195795 = true := by
  decide +kernel
def t195794 : CertTree := (.branch false t205769 [(2,t205770),(4,t205771)])
theorem t195794_ok : checkTreeNode 12 85 14 [1,5,0,8,0,4,3,10,12,9,2] [] [] t195794 = true := by
  dsimp only [t195794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205769_ok,t205770_ok,t205771_ok]
  decide +kernel
def t175327 : CertTree := (.conflictDup 5 8 8 11)
theorem t175327_ok : checkTreeNode 12 85 13 [1,5,0,0,11,4,3,12,9,8,2] [] [] t175327 = true := by
  decide +kernel
def t175326 : CertTree := (.branch false t195810 [(2,t195811),(7,t195812)])
theorem t175326_ok : checkTreeNode 12 85 13 [1,5,0,12,11,4,3,0,9,8,2] [] [] t175326 = true := by
  dsimp only [t175326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195810_ok,t195811_ok,t195812_ok]
  decide +kernel
def t175325 : CertTree := (.conflictDup 1 3 8 10)
theorem t175325_ok : checkTreeNode 12 85 13 [1,5,12,0,11,4,3,0,9,8,2] [] [] t175325 = true := by
  decide +kernel
def t175324 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t175324_ok : checkTreeNode 12 85 13 [1,5,0,0,11,4,3,0,9,8,2] [12] [] t175324 = true := by
  decide +kernel
def t175323 : CertTree := (.conflictDup 5 8 8 11)
theorem t175323_ok : checkTreeNode 12 85 13 [1,5,0,11,0,4,3,12,9,8,2] [] [] t175323 = true := by
  decide +kernel
def t175322 : CertTree := (.conflictDup 4 7 8 11)
theorem t175322_ok : checkTreeNode 12 85 13 [1,5,0,11,12,4,3,0,9,8,2] [] [] t175322 = true := by
  decide +kernel
def t175321 : CertTree := (.conflictDup 1 3 8 10)
theorem t175321_ok : checkTreeNode 12 85 13 [1,5,12,11,0,4,3,0,9,8,2] [] [] t175321 = true := by
  decide +kernel
def t175320 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175320_ok : checkTreeNode 12 85 13 [1,5,0,11,0,4,3,0,9,8,2] [12] [] t175320 = true := by
  decide +kernel
def t175319 : CertTree := (.conflictDup 5 8 8 10)
theorem t175319_ok : checkTreeNode 12 85 13 [1,5,0,0,9,4,3,12,11,8,2] [] [] t175319 = true := by
  decide +kernel
def t175318 : CertTree := (.conflictDup 3 5 8 11)
theorem t175318_ok : checkTreeNode 12 85 13 [1,5,0,12,9,4,3,0,11,8,2] [] [] t175318 = true := by
  decide +kernel
def t175317 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t175317_ok : checkTreeNode 12 85 13 [1,5,12,0,9,4,3,0,11,8,2] [] [] t175317 = true := by
  decide +kernel
def t175316 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t175316_ok : checkTreeNode 12 85 13 [1,5,0,0,9,4,3,0,11,8,2] [12] [] t175316 = true := by
  decide +kernel
def t175315 : CertTree := (.conflictDup 3 5 8 10)
theorem t175315_ok : checkTreeNode 12 85 13 [1,5,0,11,9,4,3,0,12,8,2] [] [] t175315 = true := by
  decide +kernel
def t175314 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t175314_ok : checkTreeNode 12 85 13 [1,5,0,11,9,4,3,12,0,8,2] [] [] t175314 = true := by
  decide +kernel
def t175313 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t175313_ok : checkTreeNode 12 85 13 [1,5,12,11,9,4,3,0,0,8,2] [] [] t175313 = true := by
  decide +kernel
def t175312 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175312_ok : checkTreeNode 12 85 13 [1,5,0,11,9,4,3,0,0,8,2] [12] [] t175312 = true := by
  decide +kernel
def t175311 : CertTree := (.conflictDup 5 8 8 10)
theorem t175311_ok : checkTreeNode 12 85 13 [1,5,0,9,0,4,3,12,11,8,2] [] [] t175311 = true := by
  decide +kernel
def t175310 : CertTree := (.conflictDup 3 5 8 11)
theorem t175310_ok : checkTreeNode 12 85 13 [1,5,0,9,12,4,3,0,11,8,2] [] [] t175310 = true := by
  decide +kernel
def t175309 : CertTree := (.conflictDup 2 4 8 11)
theorem t175309_ok : checkTreeNode 12 85 13 [1,5,12,9,0,4,3,0,11,8,2] [] [] t175309 = true := by
  decide +kernel
def t175308 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175308_ok : checkTreeNode 12 85 13 [1,5,0,9,0,4,3,0,11,8,2] [12] [] t175308 = true := by
  decide +kernel
def t175307 : CertTree := (.branch false t195807 [(2,t195808),(4,t195809)])
theorem t175307_ok : checkTreeNode 12 85 13 [1,5,0,9,0,4,3,11,12,8,2] [] [] t175307 = true := by
  dsimp only [t175307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195807_ok,t195808_ok,t195809_ok]
  decide +kernel
def t175306 : CertTree := (.branch false t195804 [(2,t195805),(8,t195806)])
theorem t175306_ok : checkTreeNode 12 85 13 [1,5,0,9,12,4,3,11,0,8,2] [] [] t175306 = true := by
  dsimp only [t175306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195804_ok,t195805_ok,t195806_ok]
  decide +kernel
def t175305 : CertTree := (.conflictDup 0 3 5 8)
theorem t175305_ok : checkTreeNode 12 85 13 [1,5,12,9,0,4,3,11,0,8,2] [] [] t175305 = true := by
  decide +kernel
def t175304 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175304_ok : checkTreeNode 12 85 13 [1,5,0,9,0,4,3,11,0,8,2] [12] [] t175304 = true := by
  decide +kernel
def t175303 : CertTree := (.conflictDup 3 5 8 10)
theorem t175303_ok : checkTreeNode 12 85 13 [1,5,0,9,11,4,3,0,12,8,2] [] [] t175303 = true := by
  decide +kernel
def t175302 : CertTree := (.conflictDup 4 6 6 8)
theorem t175302_ok : checkTreeNode 12 85 13 [1,5,0,9,11,4,3,12,0,8,2] [] [] t175302 = true := by
  decide +kernel
def t175301 : CertTree := (.conflictDup 0 3 4 7)
theorem t175301_ok : checkTreeNode 12 85 13 [1,5,12,9,11,4,3,0,0,8,2] [] [] t175301 = true := by
  decide +kernel
def t175300 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175300_ok : checkTreeNode 12 85 13 [1,5,0,9,11,4,3,0,0,8,2] [12] [] t175300 = true := by
  decide +kernel
def t175299 : CertTree := (.conflictDup 2 4 8 10)
theorem t175299_ok : checkTreeNode 12 85 13 [1,5,11,9,0,4,3,0,12,8,2] [] [] t175299 = true := by
  decide +kernel
def t175298 : CertTree := (.branch false t195801 [(4,t195802),(8,t195803)])
theorem t175298_ok : checkTreeNode 12 85 13 [1,5,11,9,0,4,3,12,0,8,2] [] [] t175298 = true := by
  dsimp only [t175298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195801_ok,t195802_ok,t195803_ok]
  decide +kernel
def t175297 : CertTree := (.conflictDup 1 3 4 6)
theorem t175297_ok : checkTreeNode 12 85 13 [1,5,11,9,12,4,3,0,0,8,2] [] [] t175297 = true := by
  decide +kernel
def t175296 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175296_ok : checkTreeNode 12 85 13 [1,5,11,9,0,4,3,0,0,8,2] [12] [] t175296 = true := by
  decide +kernel
def t175295 : CertTree := (.conflictDup 5 8 8 10)
theorem t175295_ok : checkTreeNode 12 85 13 [1,5,9,0,0,4,3,12,11,8,2] [] [] t175295 = true := by
  decide +kernel
def t175294 : CertTree := (.conflictDup 4 7 8 10)
theorem t175294_ok : checkTreeNode 12 85 13 [1,5,9,0,12,4,3,0,11,8,2] [] [] t175294 = true := by
  decide +kernel
def t175293 : CertTree := (.conflictDup 2 4 8 11)
theorem t175293_ok : checkTreeNode 12 85 13 [1,5,9,12,0,4,3,0,11,8,2] [] [] t175293 = true := by
  decide +kernel
def t175292 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t175292_ok : checkTreeNode 12 85 13 [1,5,9,0,0,4,3,0,11,8,2] [12] [] t175292 = true := by
  decide +kernel
def t175291 : CertTree := (.conflictDup 2 4 8 10)
theorem t175291_ok : checkTreeNode 12 85 13 [1,5,9,11,0,4,3,0,12,8,2] [] [] t175291 = true := by
  decide +kernel
def t175290 : CertTree := (.conflictDup 0 3 6 8)
theorem t175290_ok : checkTreeNode 12 85 13 [1,5,9,11,0,4,3,12,0,8,2] [] [] t175290 = true := by
  decide +kernel
def t175289 : CertTree := (.dual 1 [(1,p 0x264210)] [])
theorem t175289_ok : checkTreeNode 12 85 13 [1,5,9,11,12,4,3,0,0,8,2] [] [] t175289 = true := by
  decide +kernel
def t175288 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175288_ok : checkTreeNode 12 85 13 [1,5,9,11,0,4,3,0,0,8,2] [12] [] t175288 = true := by
  decide +kernel
def t175287 : CertTree := (.conflictDup 5 8 8 11)
theorem t175287_ok : checkTreeNode 12 85 13 [1,5,0,10,0,4,3,12,8,9,2] [] [] t175287 = true := by
  decide +kernel
def t175286 : CertTree := (.conflictDup 4 7 8 11)
theorem t175286_ok : checkTreeNode 12 85 13 [1,5,0,10,12,4,3,0,8,9,2] [] [] t175286 = true := by
  decide +kernel
def t175285 : CertTree := (.conflictDup 1 3 8 10)
theorem t175285_ok : checkTreeNode 12 85 13 [1,5,12,10,0,4,3,0,8,9,2] [] [] t175285 = true := by
  decide +kernel
def t175284 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175284_ok : checkTreeNode 12 85 13 [1,5,0,10,0,4,3,0,8,9,2] [12] [] t175284 = true := by
  decide +kernel
def t175283 : CertTree := (.conflictDup 5 8 8 11)
theorem t175283_ok : checkTreeNode 12 85 13 [1,5,10,0,0,4,3,12,8,9,2] [] [] t175283 = true := by
  decide +kernel
def t175282 : CertTree := (.conflictDup 4 7 8 11)
theorem t175282_ok : checkTreeNode 12 85 13 [1,5,10,0,12,4,3,0,8,9,2] [] [] t175282 = true := by
  decide +kernel
def t175281 : CertTree := (.branch false t195798 [(4,t195799),(7,t195800)])
theorem t175281_ok : checkTreeNode 12 85 13 [1,5,10,12,0,4,3,0,8,9,2] [] [] t175281 = true := by
  dsimp only [t175281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195798_ok,t195799_ok,t195800_ok]
  decide +kernel
def t175280 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t175280_ok : checkTreeNode 12 85 13 [1,5,10,0,0,4,3,0,8,9,2] [12] [] t175280 = true := by
  decide +kernel
def t175279 : CertTree := (.conflictDup 5 8 8 10)
theorem t175279_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,3,12,10,9,2] [] [] t175279 = true := by
  decide +kernel
def t175278 : CertTree := (.conflictDup 4 7 8 10)
theorem t175278_ok : checkTreeNode 12 85 13 [1,5,0,8,12,4,3,0,10,9,2] [] [] t175278 = true := by
  decide +kernel
def t175277 : CertTree := (.branch false t195795 [(4,t195796),(7,t195797)])
theorem t175277_ok : checkTreeNode 12 85 13 [1,5,12,8,0,4,3,0,10,9,2] [] [] t175277 = true := by
  dsimp only [t175277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195795_ok,t195796_ok,t195797_ok]
  decide +kernel
def t175276 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175276_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,3,0,10,9,2] [12] [] t175276 = true := by
  decide +kernel
def t175275 : CertTree := (.advance 6 8 t195794)
theorem t175275_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,3,10,12,9,2] [] [] t175275 = true := by
  dsimp only [t175275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195794_ok]
  decide +kernel
def t175274 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t175274_ok : checkTreeNode 12 85 13 [1,5,0,8,12,4,3,10,0,9,2] [] [] t175274 = true := by
  decide +kernel
def t175273 : CertTree := (.conflictDup 1 3 5 8)
theorem t175273_ok : checkTreeNode 12 85 13 [1,5,12,8,0,4,3,10,0,9,2] [] [] t175273 = true := by
  decide +kernel
def t175272 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175272_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,3,10,0,9,2] [12] [] t175272 = true := by
  decide +kernel
def t175271 : CertTree := (.conflictDup 1 4 8 11)
theorem t175271_ok : checkTreeNode 12 85 13 [1,5,10,8,0,4,3,0,12,9,2] [] [] t175271 = true := by
  decide +kernel
def t175270 : CertTree := (.conflictDup 1 3 6 8)
theorem t175270_ok : checkTreeNode 12 85 13 [1,5,10,8,0,4,3,12,0,9,2] [] [] t175270 = true := by
  decide +kernel
def t175269 : CertTree := (.conflictDup 0 3 4 6)
theorem t175269_ok : checkTreeNode 12 85 13 [1,5,10,8,12,4,3,0,0,9,2] [] [] t175269 = true := by
  decide +kernel
def t175268 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175268_ok : checkTreeNode 12 85 13 [1,5,10,8,0,4,3,0,0,9,2] [12] [] t175268 = true := by
  decide +kernel
def t141605 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t141605_ok : checkTreeNode 12 85 12 [1,5,0,0,0,4,3,11,9,8,2] [] [] t141605 = true := by
  decide +kernel
def t141604 : CertTree := (.branch false t175324 [(2,t175325),(3,t175326),(7,t175327)])
theorem t141604_ok : checkTreeNode 12 85 12 [1,5,0,0,11,4,3,0,9,8,2] [] [] t141604 = true := by
  dsimp only [t141604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175324_ok,t175325_ok,t175326_ok,t175327_ok]
  decide +kernel
def t141603 : CertTree := (.branch false t175320 [(2,t175321),(4,t175322),(7,t175323)])
theorem t141603_ok : checkTreeNode 12 85 12 [1,5,0,11,0,4,3,0,9,8,2] [] [] t141603 = true := by
  dsimp only [t141603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175320_ok,t175321_ok,t175322_ok,t175323_ok]
  decide +kernel
def t141602 : CertTree := (.conflictDup 0 3 8 10)
theorem t141602_ok : checkTreeNode 12 85 12 [1,5,11,0,0,4,3,0,9,8,2] [] [] t141602 = true := by
  decide +kernel
def t141601 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t141601_ok : checkTreeNode 12 85 12 [1,5,0,0,0,4,3,0,9,8,2] [11] [] t141601 = true := by
  decide +kernel
def t141600 : CertTree := (.branch false t175316 [(2,t175317),(3,t175318),(7,t175319)])
theorem t141600_ok : checkTreeNode 12 85 12 [1,5,0,0,9,4,3,0,11,8,2] [] [] t141600 = true := by
  dsimp only [t141600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175316_ok,t175317_ok,t175318_ok,t175319_ok]
  decide +kernel
def t141599 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t141599_ok : checkTreeNode 12 85 12 [1,5,0,0,9,4,3,11,0,8,2] [] [] t141599 = true := by
  decide +kernel
def t141598 : CertTree := (.branch false t175312 [(2,t175313),(7,t175314),(8,t175315)])
theorem t141598_ok : checkTreeNode 12 85 12 [1,5,0,11,9,4,3,0,0,8,2] [] [] t141598 = true := by
  dsimp only [t141598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175312_ok,t175313_ok,t175314_ok,t175315_ok]
  decide +kernel
def t141597 : CertTree := (.conflictDup 1 3 4 7)
theorem t141597_ok : checkTreeNode 12 85 12 [1,5,11,0,9,4,3,0,0,8,2] [] [] t141597 = true := by
  decide +kernel
def t141596 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t141596_ok : checkTreeNode 12 85 12 [1,5,0,0,9,4,3,0,0,8,2] [11] [] t141596 = true := by
  decide +kernel
def t141595 : CertTree := (.branch false t175308 [(2,t175309),(4,t175310),(7,t175311)])
theorem t141595_ok : checkTreeNode 12 85 12 [1,5,0,9,0,4,3,0,11,8,2] [] [] t141595 = true := by
  dsimp only [t141595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175308_ok,t175309_ok,t175310_ok,t175311_ok]
  decide +kernel
def t141594 : CertTree := (.branch false t175304 [(2,t175305),(4,t175306),(8,t175307)])
theorem t141594_ok : checkTreeNode 12 85 12 [1,5,0,9,0,4,3,11,0,8,2] [] [] t141594 = true := by
  dsimp only [t141594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175304_ok,t175305_ok,t175306_ok,t175307_ok]
  decide +kernel
def t141593 : CertTree := (.branch false t175300 [(2,t175301),(7,t175302),(8,t175303)])
theorem t141593_ok : checkTreeNode 12 85 12 [1,5,0,9,11,4,3,0,0,8,2] [] [] t141593 = true := by
  dsimp only [t141593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175300_ok,t175301_ok,t175302_ok,t175303_ok]
  decide +kernel
def t141592 : CertTree := (.branch false t175296 [(4,t175297),(7,t175298),(8,t175299)])
theorem t141592_ok : checkTreeNode 12 85 12 [1,5,11,9,0,4,3,0,0,8,2] [] [] t141592 = true := by
  dsimp only [t141592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175296_ok,t175297_ok,t175298_ok,t175299_ok]
  decide +kernel
def t141591 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141591_ok : checkTreeNode 12 85 12 [1,5,0,9,0,4,3,0,0,8,2] [11] [] t141591 = true := by
  decide +kernel
def t141590 : CertTree := (.branch false t175292 [(3,t175293),(4,t175294),(7,t175295)])
theorem t141590_ok : checkTreeNode 12 85 12 [1,5,9,0,0,4,3,0,11,8,2] [] [] t141590 = true := by
  dsimp only [t141590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175292_ok,t175293_ok,t175294_ok,t175295_ok]
  decide +kernel
def t141589 : CertTree := (.conflictDup 1 3 6 8)
theorem t141589_ok : checkTreeNode 12 85 12 [1,5,9,0,0,4,3,11,0,8,2] [] [] t141589 = true := by
  decide +kernel
def t141588 : CertTree := (.conflictDup 0 3 4 6)
theorem t141588_ok : checkTreeNode 12 85 12 [1,5,9,0,11,4,3,0,0,8,2] [] [] t141588 = true := by
  decide +kernel
def t141587 : CertTree := (.branch false t175288 [(4,t175289),(7,t175290),(8,t175291)])
theorem t141587_ok : checkTreeNode 12 85 12 [1,5,9,11,0,4,3,0,0,8,2] [] [] t141587 = true := by
  dsimp only [t141587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175288_ok,t175289_ok,t175290_ok,t175291_ok]
  decide +kernel
def t141586 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t141586_ok : checkTreeNode 12 85 12 [1,5,9,0,0,4,3,0,0,8,2] [11] [] t141586 = true := by
  decide +kernel
def t141585 : CertTree := (.branch false t175284 [(2,t175285),(4,t175286),(7,t175287)])
theorem t141585_ok : checkTreeNode 12 85 12 [1,5,0,10,0,4,3,0,8,9,2] [] [] t141585 = true := by
  dsimp only [t141585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175284_ok,t175285_ok,t175286_ok,t175287_ok]
  decide +kernel
def t141584 : CertTree := (.branch false t175280 [(3,t175281),(4,t175282),(7,t175283)])
theorem t141584_ok : checkTreeNode 12 85 12 [1,5,10,0,0,4,3,0,8,9,2] [] [] t141584 = true := by
  dsimp only [t141584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175280_ok,t175281_ok,t175282_ok,t175283_ok]
  decide +kernel
def t141583 : CertTree := (.conflictDup 5 8 8 10)
theorem t141583_ok : checkTreeNode 12 85 12 [1,5,0,0,9,4,3,11,8,10,2] [] [] t141583 = true := by
  decide +kernel
def t141582 : CertTree := (.conflictDup 3 5 8 11)
theorem t141582_ok : checkTreeNode 12 85 12 [1,5,0,11,9,4,3,0,8,10,2] [] [] t141582 = true := by
  decide +kernel
def t141581 : CertTree := (.conflictDup 1 3 4 7)
theorem t141581_ok : checkTreeNode 12 85 12 [1,5,11,0,9,4,3,0,8,10,2] [] [] t141581 = true := by
  decide +kernel
def t141580 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t141580_ok : checkTreeNode 12 85 12 [1,5,0,0,9,4,3,0,8,10,2] [11] [] t141580 = true := by
  decide +kernel
def t141579 : CertTree := (.conflictDup 5 8 8 10)
theorem t141579_ok : checkTreeNode 12 85 12 [1,5,0,9,0,4,3,11,8,10,2] [] [] t141579 = true := by
  decide +kernel
def t141578 : CertTree := (.conflictDup 3 5 8 11)
theorem t141578_ok : checkTreeNode 12 85 12 [1,5,0,9,11,4,3,0,8,10,2] [] [] t141578 = true := by
  decide +kernel
def t141577 : CertTree := (.conflictDup 2 4 8 11)
theorem t141577_ok : checkTreeNode 12 85 12 [1,5,11,9,0,4,3,0,8,10,2] [] [] t141577 = true := by
  decide +kernel
def t141576 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141576_ok : checkTreeNode 12 85 12 [1,5,0,9,0,4,3,0,8,10,2] [11] [] t141576 = true := by
  decide +kernel
def t141575 : CertTree := (.conflictDup 2 4 8 10)
theorem t141575_ok : checkTreeNode 12 85 12 [1,5,10,9,0,4,3,0,8,11,2] [] [] t141575 = true := by
  decide +kernel
def t141574 : CertTree := (.conflictDup 2 4 7 9)
theorem t141574_ok : checkTreeNode 12 85 12 [1,5,10,9,0,4,3,11,8,0,2] [] [] t141574 = true := by
  decide +kernel
def t141573 : CertTree := (.conflictDup 1 3 4 6)
theorem t141573_ok : checkTreeNode 12 85 12 [1,5,10,9,11,4,3,0,8,0,2] [] [] t141573 = true := by
  decide +kernel
def t141572 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t141572_ok : checkTreeNode 12 85 12 [1,5,10,9,0,4,3,0,8,0,2] [11] [] t141572 = true := by
  decide +kernel
def t141571 : CertTree := (.conflictDup 5 8 8 10)
theorem t141571_ok : checkTreeNode 12 85 12 [1,5,9,0,0,4,3,11,8,10,2] [] [] t141571 = true := by
  decide +kernel
def t141570 : CertTree := (.conflictDup 4 7 8 10)
theorem t141570_ok : checkTreeNode 12 85 12 [1,5,9,0,11,4,3,0,8,10,2] [] [] t141570 = true := by
  decide +kernel
def t141569 : CertTree := (.conflictDup 2 4 8 11)
theorem t141569_ok : checkTreeNode 12 85 12 [1,5,9,11,0,4,3,0,8,10,2] [] [] t141569 = true := by
  decide +kernel
def t141568 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t141568_ok : checkTreeNode 12 85 12 [1,5,9,0,0,4,3,0,8,10,2] [11] [] t141568 = true := by
  decide +kernel
def t141567 : CertTree := (.conflictDup 2 4 8 10)
theorem t141567_ok : checkTreeNode 12 85 12 [1,5,9,10,0,4,3,0,8,11,2] [] [] t141567 = true := by
  decide +kernel
def t141566 : CertTree := (.conflictDup 2 4 7 9)
theorem t141566_ok : checkTreeNode 12 85 12 [1,5,9,10,0,4,3,11,8,0,2] [] [] t141566 = true := by
  decide +kernel
def t141565 : CertTree := (.conflictDup 0 3 4 6)
theorem t141565_ok : checkTreeNode 12 85 12 [1,5,9,10,11,4,3,0,8,0,2] [] [] t141565 = true := by
  decide +kernel
def t141564 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t141564_ok : checkTreeNode 12 85 12 [1,5,9,10,0,4,3,0,8,0,2] [11] [] t141564 = true := by
  decide +kernel
def t141563 : CertTree := (.branch false t175276 [(2,t175277),(4,t175278),(7,t175279)])
theorem t141563_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,3,0,10,9,2] [] [] t141563 = true := by
  dsimp only [t141563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175276_ok,t175277_ok,t175278_ok,t175279_ok]
  decide +kernel
def t141562 : CertTree := (.branch false t175272 [(2,t175273),(4,t175274),(8,t175275)])
theorem t141562_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,3,10,0,9,2] [] [] t141562 = true := by
  dsimp only [t141562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175272_ok,t175273_ok,t175274_ok,t175275_ok]
  decide +kernel
def t141561 : CertTree := (.branch false t175268 [(4,t175269),(7,t175270),(8,t175271)])
theorem t141561_ok : checkTreeNode 12 85 12 [1,5,10,8,0,4,3,0,0,9,2] [] [] t141561 = true := by
  dsimp only [t141561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175268_ok,t175269_ok,t175270_ok,t175271_ok]
  decide +kernel
def t141560 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t141560_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,3,11,9,10,2] [] [] t141560 = true := by
  decide +kernel
def t141559 : CertTree := (.conflictDup 3 5 8 10)
theorem t141559_ok : checkTreeNode 12 85 12 [1,5,0,8,11,4,3,0,9,10,2] [] [] t141559 = true := by
  decide +kernel
def t141558 : CertTree := (.conflictDup 2 4 8 10)
theorem t141558_ok : checkTreeNode 12 85 12 [1,5,11,8,0,4,3,0,9,10,2] [] [] t141558 = true := by
  decide +kernel
def t141557 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141557_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,3,0,9,10,2] [11] [] t141557 = true := by
  decide +kernel
def t141556 : CertTree := (.conflictDup 0 3 6 8)
theorem t141556_ok : checkTreeNode 12 85 12 [1,5,8,0,0,4,3,11,9,10,2] [] [] t141556 = true := by
  decide +kernel
def t141555 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t141555_ok : checkTreeNode 12 85 12 [1,5,8,0,11,4,3,0,9,10,2] [] [] t141555 = true := by
  decide +kernel
def t141554 : CertTree := (.conflictDup 2 4 8 10)
theorem t141554_ok : checkTreeNode 12 85 12 [1,5,8,11,0,4,3,0,9,10,2] [] [] t141554 = true := by
  decide +kernel
def t141553 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t141553_ok : checkTreeNode 12 85 12 [1,5,8,0,0,4,3,0,9,10,2] [11] [] t141553 = true := by
  decide +kernel
def t102662 : CertTree := (.branch false t141601 [(2,t141602),(3,t141603),(4,t141604),(7,t141605)])
theorem t102662_ok : checkTreeNode 12 85 11 [1,5,0,0,0,4,3,0,9,8,2] [] [] t102662 = true := by
  dsimp only [t102662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141601_ok,t141602_ok,t141603_ok,t141604_ok,t141605_ok]
  decide +kernel
def t102661 : CertTree := (.branch false t141596 [(2,t141597),(3,t141598),(7,t141599),(8,t141600)])
theorem t102661_ok : checkTreeNode 12 85 11 [1,5,0,0,9,4,3,0,0,8,2] [] [] t102661 = true := by
  dsimp only [t102661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141596_ok,t141597_ok,t141598_ok,t141599_ok,t141600_ok]
  decide +kernel
def t102660 : CertTree := (.branch false t141591 [(2,t141592),(4,t141593),(7,t141594),(8,t141595)])
theorem t102660_ok : checkTreeNode 12 85 11 [1,5,0,9,0,4,3,0,0,8,2] [] [] t102660 = true := by
  dsimp only [t102660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141591_ok,t141592_ok,t141593_ok,t141594_ok,t141595_ok]
  decide +kernel
def t102659 : CertTree := (.branch false t141586 [(3,t141587),(4,t141588),(7,t141589),(8,t141590)])
theorem t102659_ok : checkTreeNode 12 85 11 [1,5,9,0,0,4,3,0,0,8,2] [] [] t102659 = true := by
  dsimp only [t102659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141586_ok,t141587_ok,t141588_ok,t141589_ok,t141590_ok]
  decide +kernel
def t102658 : CertTree := (.conflictDup 5 8 8 10)
theorem t102658_ok : checkTreeNode 12 85 11 [1,5,0,0,0,4,3,10,8,9,2] [] [] t102658 = true := by
  decide +kernel
def t102657 : CertTree := (.conflictDup 4 7 8 10)
theorem t102657_ok : checkTreeNode 12 85 11 [1,5,0,0,10,4,3,0,8,9,2] [] [] t102657 = true := by
  decide +kernel
def t102656 : CertTree := (.advance 9 11 t141585)
theorem t102656_ok : checkTreeNode 12 85 11 [1,5,0,10,0,4,3,0,8,9,2] [] [] t102656 = true := by
  dsimp only [t102656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141585_ok]
  decide +kernel
def t102655 : CertTree := (.advance 9 11 t141584)
theorem t102655_ok : checkTreeNode 12 85 11 [1,5,10,0,0,4,3,0,8,9,2] [] [] t102655 = true := by
  dsimp only [t102655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141584_ok]
  decide +kernel
def t102654 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t102654_ok : checkTreeNode 12 85 11 [1,5,0,0,0,4,3,0,8,9,2] [10] [] t102654 = true := by
  decide +kernel
def t102653 : CertTree := (.branch false t141580 [(2,t141581),(3,t141582),(7,t141583)])
theorem t102653_ok : checkTreeNode 12 85 11 [1,5,0,0,9,4,3,0,8,10,2] [] [] t102653 = true := by
  dsimp only [t102653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141580_ok,t141581_ok,t141582_ok,t141583_ok]
  decide +kernel
def t102652 : CertTree := (.conflictDup 4 6 6 8)
theorem t102652_ok : checkTreeNode 12 85 11 [1,5,0,0,9,4,3,10,8,0,2] [] [] t102652 = true := by
  decide +kernel
def t102651 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102651_ok : checkTreeNode 12 85 11 [1,5,0,10,9,4,3,0,8,0,2] [] [] t102651 = true := by
  decide +kernel
def t102650 : CertTree := (.conflictDup 0 3 4 7)
theorem t102650_ok : checkTreeNode 12 85 11 [1,5,10,0,9,4,3,0,8,0,2] [] [] t102650 = true := by
  decide +kernel
def t102649 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t102649_ok : checkTreeNode 12 85 11 [1,5,0,0,9,4,3,0,8,0,2] [10] [] t102649 = true := by
  decide +kernel
def t102648 : CertTree := (.branch false t141576 [(2,t141577),(4,t141578),(7,t141579)])
theorem t102648_ok : checkTreeNode 12 85 11 [1,5,0,9,0,4,3,0,8,10,2] [] [] t102648 = true := by
  dsimp only [t102648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141576_ok,t141577_ok,t141578_ok,t141579_ok]
  decide +kernel
def t102647 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102647_ok : checkTreeNode 12 85 11 [1,5,0,9,0,4,3,10,8,0,2] [] [] t102647 = true := by
  decide +kernel
def t102646 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t102646_ok : checkTreeNode 12 85 11 [1,5,0,9,10,4,3,0,8,0,2] [] [] t102646 = true := by
  decide +kernel
def t102645 : CertTree := (.branch false t141572 [(4,t141573),(7,t141574),(9,t141575)])
theorem t102645_ok : checkTreeNode 12 85 11 [1,5,10,9,0,4,3,0,8,0,2] [] [] t102645 = true := by
  dsimp only [t102645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141572_ok,t141573_ok,t141574_ok,t141575_ok]
  decide +kernel
def t102644 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102644_ok : checkTreeNode 12 85 11 [1,5,0,9,0,4,3,0,8,0,2] [10] [] t102644 = true := by
  decide +kernel
def t102643 : CertTree := (.branch false t141568 [(3,t141569),(4,t141570),(7,t141571)])
theorem t102643_ok : checkTreeNode 12 85 11 [1,5,9,0,0,4,3,0,8,10,2] [] [] t102643 = true := by
  dsimp only [t102643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141568_ok,t141569_ok,t141570_ok,t141571_ok]
  decide +kernel
def t102642 : CertTree := (.dual 10003 [(313,p 0x2e5a922d482268841842082102),(937,p 0x2e5a922d481e68841842082102),(313,p 0x172d491e68841842082102),(625,p 0x2d4a1e2108)] [])
theorem t102642_ok : checkTreeNode 12 85 11 [1,5,9,0,0,4,3,10,8,0,2] [] [] t102642 = true := by
  decide +kernel
def t102641 : CertTree := (.conflictDup 1 3 4 6)
theorem t102641_ok : checkTreeNode 12 85 11 [1,5,9,0,10,4,3,0,8,0,2] [] [] t102641 = true := by
  decide +kernel
def t102640 : CertTree := (.branch false t141564 [(4,t141565),(7,t141566),(9,t141567)])
theorem t102640_ok : checkTreeNode 12 85 11 [1,5,9,10,0,4,3,0,8,0,2] [] [] t102640 = true := by
  dsimp only [t102640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141564_ok,t141565_ok,t141566_ok,t141567_ok]
  decide +kernel
def t102639 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t102639_ok : checkTreeNode 12 85 11 [1,5,9,0,0,4,3,0,8,0,2] [10] [] t102639 = true := by
  decide +kernel
def t102638 : CertTree := (.conflictDup 4 6 9 11)
theorem t102638_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,3,0,9,10,2] [] [] t102638 = true := by
  decide +kernel
def t102637 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t102637_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,3,10,9,0,2] [] [] t102637 = true := by
  decide +kernel
def t102636 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102636_ok : checkTreeNode 12 85 11 [1,5,0,10,8,4,3,0,9,0,2] [] [] t102636 = true := by
  decide +kernel
def t102635 : CertTree := (.conflictDup 1 3 4 7)
theorem t102635_ok : checkTreeNode 12 85 11 [1,5,10,0,8,4,3,0,9,0,2] [] [] t102635 = true := by
  decide +kernel
def t102634 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t102634_ok : checkTreeNode 12 85 11 [1,5,0,0,8,4,3,0,9,0,2] [10] [] t102634 = true := by
  decide +kernel
def t102633 : CertTree := (.advance 9 11 t141563)
theorem t102633_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,0,10,9,2] [] [] t102633 = true := by
  dsimp only [t102633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141563_ok]
  decide +kernel
def t102632 : CertTree := (.advance 9 11 t141562)
theorem t102632_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,10,0,9,2] [] [] t102632 = true := by
  dsimp only [t102632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141562_ok]
  decide +kernel
def t102631 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t102631_ok : checkTreeNode 12 85 11 [1,5,0,8,10,4,3,0,0,9,2] [] [] t102631 = true := by
  decide +kernel
def t102630 : CertTree := (.advance 9 11 t141561)
theorem t102630_ok : checkTreeNode 12 85 11 [1,5,10,8,0,4,3,0,0,9,2] [] [] t102630 = true := by
  dsimp only [t102630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141561_ok]
  decide +kernel
def t102629 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t102629_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,0,0,9,2] [10] [] t102629 = true := by
  decide +kernel
def t102628 : CertTree := (.branch false t141557 [(2,t141558),(4,t141559),(7,t141560)])
theorem t102628_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,0,9,10,2] [] [] t102628 = true := by
  dsimp only [t102628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141557_ok,t141558_ok,t141559_ok,t141560_ok]
  decide +kernel
def t102627 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102627_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,10,9,0,2] [] [] t102627 = true := by
  decide +kernel
def t102626 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t102626_ok : checkTreeNode 12 85 11 [1,5,0,8,10,4,3,0,9,0,2] [] [] t102626 = true := by
  decide +kernel
def t102625 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t102625_ok : checkTreeNode 12 85 11 [1,5,10,8,0,4,3,0,9,0,2] [] [] t102625 = true := by
  decide +kernel
def t102624 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102624_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,0,9,0,2] [10] [] t102624 = true := by
  decide +kernel
def t102623 : CertTree := (.conflictDup 6 8 9 11)
theorem t102623_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,9,0,10,2] [] [] t102623 = true := by
  decide +kernel
def t102622 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102622_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,9,10,0,2] [] [] t102622 = true := by
  decide +kernel
def t102621 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t102621_ok : checkTreeNode 12 85 11 [1,5,0,8,10,4,3,9,0,0,2] [] [] t102621 = true := by
  decide +kernel
def t102620 : CertTree := (.conflictDup 0 3 5 8)
theorem t102620_ok : checkTreeNode 12 85 11 [1,5,10,8,0,4,3,9,0,0,2] [] [] t102620 = true := by
  decide +kernel
def t102619 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t102619_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,3,9,0,0,2] [10] [] t102619 = true := by
  decide +kernel
def t102618 : CertTree := (.branch false t141553 [(3,t141554),(4,t141555),(7,t141556)])
theorem t102618_ok : checkTreeNode 12 85 11 [1,5,8,0,0,4,3,0,9,10,2] [] [] t102618 = true := by
  dsimp only [t102618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141553_ok,t141554_ok,t141555_ok,t141556_ok]
  decide +kernel
def t102617 : CertTree := (.conflictDup 1 3 6 8)
theorem t102617_ok : checkTreeNode 12 85 11 [1,5,8,0,0,4,3,10,9,0,2] [] [] t102617 = true := by
  decide +kernel
def t102616 : CertTree := (.conflictDup 0 3 4 6)
theorem t102616_ok : checkTreeNode 12 85 11 [1,5,8,0,10,4,3,0,9,0,2] [] [] t102616 = true := by
  decide +kernel
def t102615 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t102615_ok : checkTreeNode 12 85 11 [1,5,8,10,0,4,3,0,9,0,2] [] [] t102615 = true := by
  decide +kernel
def t102614 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t102614_ok : checkTreeNode 12 85 11 [1,5,8,0,0,4,3,0,9,0,2] [10] [] t102614 = true := by
  decide +kernel
def t64665 : CertTree := (.advance 9 11 t102662)
theorem t64665_ok : checkTreeNode 12 85 10 [1,5,0,0,0,4,3,0,9,8,2] [] [] t64665 = true := by
  dsimp only [t64665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102662_ok]
  decide +kernel
def t64664 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t64664_ok : checkTreeNode 12 85 10 [1,5,0,0,0,4,3,9,0,8,2] [] [] t64664 = true := by
  decide +kernel
def t64663 : CertTree := (.advance 9 11 t102661)
theorem t64663_ok : checkTreeNode 12 85 10 [1,5,0,0,9,4,3,0,0,8,2] [] [] t64663 = true := by
  dsimp only [t64663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102661_ok]
  decide +kernel
def t64662 : CertTree := (.advance 9 11 t102660)
theorem t64662_ok : checkTreeNode 12 85 10 [1,5,0,9,0,4,3,0,0,8,2] [] [] t64662 = true := by
  dsimp only [t64662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102660_ok]
  decide +kernel
def t64661 : CertTree := (.advance 9 11 t102659)
theorem t64661_ok : checkTreeNode 12 85 10 [1,5,9,0,0,4,3,0,0,8,2] [] [] t64661 = true := by
  dsimp only [t64661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102659_ok]
  decide +kernel
def t64660 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t64660_ok : checkTreeNode 12 85 10 [1,5,0,0,0,4,3,0,0,8,2] [9] [] t64660 = true := by
  decide +kernel
def t64659 : CertTree := (.branch false t102654 [(2,t102655),(3,t102656),(4,t102657),(7,t102658)])
theorem t64659_ok : checkTreeNode 12 85 10 [1,5,0,0,0,4,3,0,8,9,2] [] [] t64659 = true := by
  dsimp only [t64659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102654_ok,t102655_ok,t102656_ok,t102657_ok,t102658_ok]
  decide +kernel
def t64658 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c5a8c4d134418820c2),(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t64658_ok : checkTreeNode 12 85 10 [1,5,0,0,0,4,3,9,8,0,2] [] [] t64658 = true := by
  decide +kernel
def t64657 : CertTree := (.branch false t102649 [(2,t102650),(3,t102651),(7,t102652),(9,t102653)])
theorem t64657_ok : checkTreeNode 12 85 10 [1,5,0,0,9,4,3,0,8,0,2] [] [] t64657 = true := by
  dsimp only [t64657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102649_ok,t102650_ok,t102651_ok,t102652_ok,t102653_ok]
  decide +kernel
def t64656 : CertTree := (.branch false t102644 [(2,t102645),(4,t102646),(7,t102647),(9,t102648)])
theorem t64656_ok : checkTreeNode 12 85 10 [1,5,0,9,0,4,3,0,8,0,2] [] [] t64656 = true := by
  dsimp only [t64656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102644_ok,t102645_ok,t102646_ok,t102647_ok,t102648_ok]
  decide +kernel
def t64655 : CertTree := (.branch false t102639 [(3,t102640),(4,t102641),(7,t102642),(9,t102643)])
theorem t64655_ok : checkTreeNode 12 85 10 [1,5,9,0,0,4,3,0,8,0,2] [] [] t64655 = true := by
  dsimp only [t64655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102639_ok,t102640_ok,t102641_ok,t102642_ok,t102643_ok]
  decide +kernel
def t64654 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t64654_ok : checkTreeNode 12 85 10 [1,5,0,0,0,4,3,0,8,0,2] [9] [] t64654 = true := by
  decide +kernel
def t64653 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t64653_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,3,0,0,9,2] [] [] t64653 = true := by
  decide +kernel
def t64652 : CertTree := (.branch false t102634 [(2,t102635),(3,t102636),(7,t102637),(9,t102638)])
theorem t64652_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,3,0,9,0,2] [] [] t64652 = true := by
  dsimp only [t64652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102634_ok,t102635_ok,t102636_ok,t102637_ok,t102638_ok]
  decide +kernel
def t64651 : CertTree := (.conflictDup 4 6 6 8)
theorem t64651_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,3,9,0,0,2] [] [] t64651 = true := by
  decide +kernel
def t64650 : CertTree := (.dual 40 [(2,p 0x175d72d071683094144a083c718838c2),(1,p 0x5d74c841c420c24418820c2),(4,p 0x174c842018c6),(4,p 0x2e4a52)] [])
theorem t64650_ok : checkTreeNode 12 85 10 [1,5,0,9,8,4,3,0,0,0,2] [] [] t64650 = true := by
  decide +kernel
def t64649 : CertTree := (.conflictDup 0 3 4 7)
theorem t64649_ok : checkTreeNode 12 85 10 [1,5,9,0,8,4,3,0,0,0,2] [] [] t64649 = true := by
  decide +kernel
def t64648 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64648_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,3,0,0,0,2] [9] [] t64648 = true := by
  decide +kernel
def t64647 : CertTree := (.branch false t102629 [(2,t102630),(4,t102631),(7,t102632),(8,t102633)])
theorem t64647_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,3,0,0,9,2] [] [] t64647 = true := by
  dsimp only [t64647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102629_ok,t102630_ok,t102631_ok,t102632_ok,t102633_ok]
  decide +kernel
def t64646 : CertTree := (.branch false t102624 [(2,t102625),(4,t102626),(7,t102627),(9,t102628)])
theorem t64646_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,3,0,9,0,2] [] [] t64646 = true := by
  dsimp only [t64646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102624_ok,t102625_ok,t102626_ok,t102627_ok,t102628_ok]
  decide +kernel
def t64645 : CertTree := (.branch false t102619 [(2,t102620),(4,t102621),(8,t102622),(9,t102623)])
theorem t64645_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,3,9,0,0,2] [] [] t64645 = true := by
  dsimp only [t64645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102619_ok,t102620_ok,t102621_ok,t102622_ok,t102623_ok]
  decide +kernel
def t64644 : CertTree := (.dual 40 [(2,p 0x175d72d071683094144a083c718838c2),(1,p 0x5d74c841c420c24418820c2),(4,p 0x174c842018c6),(4,p 0x2e4a52)] [])
theorem t64644_ok : checkTreeNode 12 85 10 [1,5,0,8,9,4,3,0,0,0,2] [] [] t64644 = true := by
  decide +kernel
def t64643 : CertTree := (.dual 5 [(1,p 0x2eba64a0e21061e3148)] [])
theorem t64643_ok : checkTreeNode 12 85 10 [1,5,9,8,0,4,3,0,0,0,2] [] [] t64643 = true := by
  decide +kernel
def t64642 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64642_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,3,0,0,0,2] [9] [] t64642 = true := by
  decide +kernel
def t64641 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t64641_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,3,0,0,9,2] [] [] t64641 = true := by
  decide +kernel
def t64640 : CertTree := (.branch false t102614 [(3,t102615),(4,t102616),(7,t102617),(9,t102618)])
theorem t64640_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,3,0,9,0,2] [] [] t64640 = true := by
  dsimp only [t64640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102614_ok,t102615_ok,t102616_ok,t102617_ok,t102618_ok]
  decide +kernel
def t64639 : CertTree := (.dual 10003 [(625,p 0x175cb4a05a4e25262278c41852082902),(313,p 0x175c94a04a4e25261e48841842082102),(1875,p 0x172529162108)] [])
theorem t64639_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,3,9,0,0,2] [] [] t64639 = true := by
  decide +kernel
def t64638 : CertTree := (.conflictDup 1 3 4 6)
theorem t64638_ok : checkTreeNode 12 85 10 [1,5,8,0,9,4,3,0,0,0,2] [] [] t64638 = true := by
  decide +kernel
def t64637 : CertTree := (.dual 5 [(1,p 0x2eba64a0e21061e3148)] [])
theorem t64637_ok : checkTreeNode 12 85 10 [1,5,8,9,0,4,3,0,0,0,2] [] [] t64637 = true := by
  decide +kernel
def t64636 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e25062278c41852082902),(1,p 0x2ebae4a0e21061e68a41842082102),(2,p 0x2ebae420e21061e68841842082102),(3,p 0x175d121071a2908),(1,p 0x5a942108162108)] [])
theorem t64636_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,3,0,0,0,2] [9] [] t64636 = true := by
  decide +kernel
def t34612 : CertTree := (.branch false t64660 [(2,t64661),(3,t64662),(4,t64663),(7,t64664),(8,t64665)])
theorem t34612_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,3,0,0,8,2] [] [] t34612 = true := by
  dsimp only [t34612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64660_ok,t64661_ok,t64662_ok,t64663_ok,t64664_ok,t64665_ok]
  decide +kernel
def t34611 : CertTree := (.branch false t64654 [(2,t64655),(3,t64656),(4,t64657),(7,t64658),(9,t64659)])
theorem t34611_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,3,0,8,0,2] [] [] t34611 = true := by
  dsimp only [t34611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64654_ok,t64655_ok,t64656_ok,t64657_ok,t64658_ok,t64659_ok]
  decide +kernel
def t34610 : CertTree := (.dual 10000 [(1111,p 0x2eb94940949c4a4c44f24418820c2),(556,p 0x2e4a522c91c318818c2),(1666,p 0x5c94a459218c6)] [])
theorem t34610_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,3,8,0,0,2] [] [] t34610 = true := by
  decide +kernel
def t34609 : CertTree := (.branch false t64648 [(2,t64649),(3,t64650),(7,t64651),(8,t64652),(9,t64653)])
theorem t34609_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,3,0,0,0,2] [] [] t34609 = true := by
  dsimp only [t34609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64648_ok,t64649_ok,t64650_ok,t64651_ok,t64652_ok,t64653_ok]
  decide +kernel
def t34608 : CertTree := (.branch false t64642 [(2,t64643),(4,t64644),(7,t64645),(8,t64646),(9,t64647)])
theorem t34608_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,3,0,0,0,2] [] [] t34608 = true := by
  dsimp only [t34608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64642_ok,t64643_ok,t64644_ok,t64645_ok,t64646_ok,t64647_ok]
  decide +kernel
def t34607 : CertTree := (.branch false t64636 [(3,t64637),(4,t64638),(7,t64639),(8,t64640),(9,t64641)])
theorem t34607_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,3,0,0,0,2] [] [] t34607 = true := by
  dsimp only [t34607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64636_ok,t64637_ok,t64638_ok,t64639_ok,t64640_ok,t64641_ok]
  decide +kernel
def t34606 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t34606_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,3,0,0,0,2] [8] [] t34606 = true := by
  decide +kernel
def t17510 : CertTree := (.branch false t34606 [(2,t34607),(3,t34608),(4,t34609),(7,t34610),(8,t34611),(9,t34612)])
theorem t17510_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,3,0,0,0,2] [] [] t17510 = true := by
  dsimp only [t17510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34606_ok,t34607_ok,t34608_ok,t34609_ok,t34610_ok,t34611_ok,t34612_ok]
  decide +kernel
def t8165 : CertTree := (.advance 5 7 t17510)
theorem t8165_ok : checkTreeNode 12 85 7 [1,5,0,0,0,4,3,0,0,0,2] [] [] t8165 = true := by
  dsimp only [t8165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17510_ok]
  decide +kernel
def t3093 : CertTree := (.advance 0 2 t8165)
theorem t3093_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,3,0,0,0,2] [] [] t3093 = true := by
  dsimp only [t3093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8165_ok]
  decide +kernel
end Pure12L85
