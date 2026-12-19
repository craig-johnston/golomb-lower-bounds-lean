import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204838 : CertTree := (.conflictDup 4 6 8 10)
theorem t204838_ok : checkTreeNode 12 85 15 [1,8,3,0,13,5,10,7,14,4,2] [] [] t204838 = true := by
  decide +kernel
def t204837 : CertTree := (.conflictDup 2 4 6 8)
theorem t204837_ok : checkTreeNode 12 85 15 [1,8,3,14,13,5,10,7,0,4,2] [] [] t204837 = true := by
  decide +kernel
def t204836 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204836_ok : checkTreeNode 12 85 15 [1,8,3,0,13,5,10,7,0,4,2] [14] [] t204836 = true := by
  decide +kernel
def t204835 : CertTree := (.conflictDup 5 7 8 11)
theorem t204835_ok : checkTreeNode 12 85 15 [1,8,3,0,10,5,14,7,13,4,2] [] [] t204835 = true := by
  decide +kernel
def t204834 : CertTree := (.conflictDup 2 4 8 10)
theorem t204834_ok : checkTreeNode 12 85 15 [1,8,3,14,10,5,0,7,13,4,2] [] [] t204834 = true := by
  decide +kernel
def t204833 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204833_ok : checkTreeNode 12 85 15 [1,8,3,0,10,5,0,7,13,4,2] [14] [] t204833 = true := by
  decide +kernel
def t204832 : CertTree := (.conflictDup 6 8 8 11)
theorem t204832_ok : checkTreeNode 12 85 15 [1,8,3,0,10,5,13,7,14,4,2] [] [] t204832 = true := by
  decide +kernel
def t204831 : CertTree := (.conflictDup 1 4 5 8)
theorem t204831_ok : checkTreeNode 12 85 15 [1,8,3,14,10,5,13,7,0,4,2] [] [] t204831 = true := by
  decide +kernel
def t204830 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204830_ok : checkTreeNode 12 85 15 [1,8,3,0,10,5,13,7,0,4,2] [14] [] t204830 = true := by
  decide +kernel
def t204829 : CertTree := (.conflictDup 0 4 7 10)
theorem t204829_ok : checkTreeNode 12 85 15 [1,8,3,13,10,5,0,7,14,4,2] [] [] t204829 = true := by
  decide +kernel
def t204828 : CertTree := (.conflictDup 2 5 5 8)
theorem t204828_ok : checkTreeNode 12 85 15 [1,8,3,13,10,5,14,7,0,4,2] [] [] t204828 = true := by
  decide +kernel
def t204827 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204827_ok : checkTreeNode 12 85 15 [1,8,3,13,10,5,0,7,0,4,2] [14] [] t204827 = true := by
  decide +kernel
def t193758 : CertTree := (.conflictDup 6 8 8 10)
theorem t193758_ok : checkTreeNode 12 85 14 [1,8,3,0,0,5,10,7,13,4,2] [] [] t193758 = true := by
  decide +kernel
def t193757 : CertTree := (.branch false t204836 [(3,t204837),(8,t204838)])
theorem t193757_ok : checkTreeNode 12 85 14 [1,8,3,0,13,5,10,7,0,4,2] [] [] t193757 = true := by
  dsimp only [t193757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204836_ok,t204837_ok,t204838_ok]
  decide +kernel
def t193756 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t193756_ok : checkTreeNode 12 85 14 [1,8,3,13,0,5,10,7,0,4,2] [] [] t193756 = true := by
  decide +kernel
def t193755 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t193755_ok : checkTreeNode 12 85 14 [1,8,3,0,0,5,10,7,0,4,2] [13] [] t193755 = true := by
  decide +kernel
def t193754 : CertTree := (.branch false t204833 [(3,t204834),(6,t204835)])
theorem t193754_ok : checkTreeNode 12 85 14 [1,8,3,0,10,5,0,7,13,4,2] [] [] t193754 = true := by
  dsimp only [t193754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204833_ok,t204834_ok,t204835_ok]
  decide +kernel
def t193753 : CertTree := (.branch false t204830 [(3,t204831),(8,t204832)])
theorem t193753_ok : checkTreeNode 12 85 14 [1,8,3,0,10,5,13,7,0,4,2] [] [] t193753 = true := by
  dsimp only [t193753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204830_ok,t204831_ok,t204832_ok]
  decide +kernel
def t193752 : CertTree := (.branch false t204827 [(6,t204828),(8,t204829)])
theorem t193752_ok : checkTreeNode 12 85 14 [1,8,3,13,10,5,0,7,0,4,2] [] [] t193752 = true := by
  dsimp only [t193752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204827_ok,t204828_ok,t204829_ok]
  decide +kernel
def t193751 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193751_ok : checkTreeNode 12 85 14 [1,8,3,0,10,5,0,7,0,4,2] [13] [] t193751 = true := by
  decide +kernel
def t171678 : CertTree := (.branch false t193755 [(3,t193756),(4,t193757),(8,t193758)])
theorem t171678_ok : checkTreeNode 12 85 13 [1,8,3,0,0,5,10,7,0,4,2] [] [] t171678 = true := by
  dsimp only [t171678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193755_ok,t193756_ok,t193757_ok,t193758_ok]
  decide +kernel
def t171677 : CertTree := (.branch false t193751 [(3,t193752),(6,t193753),(8,t193754)])
theorem t171677_ok : checkTreeNode 12 85 13 [1,8,3,0,10,5,0,7,0,4,2] [] [] t171677 = true := by
  dsimp only [t171677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193751_ok,t193752_ok,t193753_ok,t193754_ok]
  decide +kernel
def t136935 : CertTree := (.advance 0 3 t171678)
theorem t136935_ok : checkTreeNode 12 85 12 [1,8,3,0,0,5,10,7,0,4,2] [] [] t136935 = true := by
  dsimp only [t136935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171678_ok]
  decide +kernel
def t136934 : CertTree := (.advance 0 3 t171677)
theorem t136934_ok : checkTreeNode 12 85 12 [1,8,3,0,10,5,0,7,0,4,2] [] [] t136934 = true := by
  dsimp only [t136934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171677_ok]
  decide +kernel
def t136933 : CertTree := (.conflictDup 6 8 8 11)
theorem t136933_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,9,8,11,4,2] [] [] t136933 = true := by
  decide +kernel
def t136932 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136932_ok : checkTreeNode 12 85 12 [1,0,3,7,11,5,9,8,0,4,2] [] [] t136932 = true := by
  decide +kernel
def t136931 : CertTree := (.conflictDup 0 4 5 8)
theorem t136931_ok : checkTreeNode 12 85 12 [1,11,3,7,0,5,9,8,0,4,2] [] [] t136931 = true := by
  decide +kernel
def t136930 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136930_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,9,8,0,4,2] [11] [] t136930 = true := by
  decide +kernel
def t136929 : CertTree := (.conflictDup 6 8 8 11)
theorem t136929_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,8,9,11,4,2] [] [] t136929 = true := by
  decide +kernel
def t136928 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t136928_ok : checkTreeNode 12 85 12 [1,0,3,7,11,5,8,9,0,4,2] [] [] t136928 = true := by
  decide +kernel
def t136927 : CertTree := (.conflictDup 0 4 5 8)
theorem t136927_ok : checkTreeNode 12 85 12 [1,11,3,7,0,5,8,9,0,4,2] [] [] t136927 = true := by
  decide +kernel
def t136926 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136926_ok : checkTreeNode 12 85 12 [1,0,3,7,0,5,8,9,0,4,2] [11] [] t136926 = true := by
  decide +kernel
def t98389 : CertTree := (.conflictDup 4 6 8 10)
theorem t98389_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,8,7,10,4,2] [] [] t98389 = true := by
  decide +kernel
def t98388 : CertTree := (.conflictDup 2 4 5 7)
theorem t98388_ok : checkTreeNode 12 85 11 [1,0,3,10,9,5,8,7,0,4,2] [] [] t98388 = true := by
  decide +kernel
def t98387 : CertTree := (.conflictDup 1 3 5 7)
theorem t98387_ok : checkTreeNode 12 85 11 [1,10,3,0,9,5,8,7,0,4,2] [] [] t98387 = true := by
  decide +kernel
def t98386 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98386_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,8,7,0,4,2] [10] [] t98386 = true := by
  decide +kernel
def t98385 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98385_ok : checkTreeNode 12 85 11 [1,0,3,9,0,5,8,7,10,4,2] [] [] t98385 = true := by
  decide +kernel
def t98384 : CertTree := (.conflictDup 4 6 6 8)
theorem t98384_ok : checkTreeNode 12 85 11 [1,0,3,9,10,5,8,7,0,4,2] [] [] t98384 = true := by
  decide +kernel
def t98383 : CertTree := (.conflictDup 1 3 5 7)
theorem t98383_ok : checkTreeNode 12 85 11 [1,10,3,9,0,5,8,7,0,4,2] [] [] t98383 = true := by
  decide +kernel
def t98382 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98382_ok : checkTreeNode 12 85 11 [1,0,3,9,0,5,8,7,0,4,2] [10] [] t98382 = true := by
  decide +kernel
def t98381 : CertTree := (.conflictDup 6 8 8 11)
theorem t98381_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,9,7,10,4,2] [] [] t98381 = true := by
  decide +kernel
def t98380 : CertTree := (.conflictDup 2 5 5 8)
theorem t98380_ok : checkTreeNode 12 85 11 [1,0,3,10,8,5,9,7,0,4,2] [] [] t98380 = true := by
  decide +kernel
def t98379 : CertTree := (.conflictDup 0 3 5 7)
theorem t98379_ok : checkTreeNode 12 85 11 [1,10,3,0,8,5,9,7,0,4,2] [] [] t98379 = true := by
  decide +kernel
def t98378 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98378_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,9,7,0,4,2] [10] [] t98378 = true := by
  decide +kernel
def t98377 : CertTree := (.conflictDup 6 8 8 11)
theorem t98377_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,9,7,10,4,2] [] [] t98377 = true := by
  decide +kernel
def t98376 : CertTree := (.conflictDup 2 5 5 8)
theorem t98376_ok : checkTreeNode 12 85 11 [1,0,3,8,10,5,9,7,0,4,2] [] [] t98376 = true := by
  decide +kernel
def t98375 : CertTree := (.conflictDup 1 4 5 8)
theorem t98375_ok : checkTreeNode 12 85 11 [1,10,3,8,0,5,9,7,0,4,2] [] [] t98375 = true := by
  decide +kernel
def t98374 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98374_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,9,7,0,4,2] [10] [] t98374 = true := by
  decide +kernel
def t98373 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t98373_ok : checkTreeNode 12 85 11 [1,8,3,0,0,5,0,7,10,4,2] [] [] t98373 = true := by
  decide +kernel
def t98372 : CertTree := (.advance 1 3 t136935)
theorem t98372_ok : checkTreeNode 12 85 11 [1,8,3,0,0,5,10,7,0,4,2] [] [] t98372 = true := by
  dsimp only [t98372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136935_ok]
  decide +kernel
def t98371 : CertTree := (.advance 1 3 t136934)
theorem t98371_ok : checkTreeNode 12 85 11 [1,8,3,0,10,5,0,7,0,4,2] [] [] t98371 = true := by
  dsimp only [t98371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136934_ok]
  decide +kernel
def t98370 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3452902946),(3333,p 0x739c294a)] [])
theorem t98370_ok : checkTreeNode 12 85 11 [1,8,3,10,0,5,0,7,0,4,2] [] [] t98370 = true := by
  decide +kernel
def t98369 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t98369_ok : checkTreeNode 12 85 11 [1,8,3,0,0,5,0,7,0,4,2] [10] [] t98369 = true := by
  decide +kernel
def t98368 : CertTree := (.conflictDup 4 6 8 10)
theorem t98368_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,7,8,10,4,2] [] [] t98368 = true := by
  decide +kernel
def t98367 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t98367_ok : checkTreeNode 12 85 11 [1,0,3,10,9,5,7,8,0,4,2] [] [] t98367 = true := by
  decide +kernel
def t98366 : CertTree := (.conflictDup 0 3 4 6)
theorem t98366_ok : checkTreeNode 12 85 11 [1,10,3,0,9,5,7,8,0,4,2] [] [] t98366 = true := by
  decide +kernel
def t98365 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98365_ok : checkTreeNode 12 85 11 [1,0,3,0,9,5,7,8,0,4,2] [10] [] t98365 = true := by
  decide +kernel
def t98364 : CertTree := (.conflictDup 6 8 8 11)
theorem t98364_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,7,9,10,4,2] [] [] t98364 = true := by
  decide +kernel
def t98363 : CertTree := (.conflictDup 2 5 5 8)
theorem t98363_ok : checkTreeNode 12 85 11 [1,0,3,10,8,5,7,9,0,4,2] [] [] t98363 = true := by
  decide +kernel
def t98362 : CertTree := (.conflictDup 1 3 4 6)
theorem t98362_ok : checkTreeNode 12 85 11 [1,10,3,0,8,5,7,9,0,4,2] [] [] t98362 = true := by
  decide +kernel
def t98361 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98361_ok : checkTreeNode 12 85 11 [1,0,3,0,8,5,7,9,0,4,2] [10] [] t98361 = true := by
  decide +kernel
def t98360 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98360_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,7,10,9,4,2] [] [] t98360 = true := by
  decide +kernel
def t98359 : CertTree := (.conflictDup 4 6 8 11)
theorem t98359_ok : checkTreeNode 12 85 11 [1,0,3,8,10,5,7,0,9,4,2] [] [] t98359 = true := by
  decide +kernel
def t98358 : CertTree := (.conflictDup 1 3 8 10)
theorem t98358_ok : checkTreeNode 12 85 11 [1,10,3,8,0,5,7,0,9,4,2] [] [] t98358 = true := by
  decide +kernel
def t98357 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t98357_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,7,0,9,4,2] [10] [] t98357 = true := by
  decide +kernel
def t98356 : CertTree := (.conflictDup 6 8 8 11)
theorem t98356_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,7,9,10,4,2] [] [] t98356 = true := by
  decide +kernel
def t98355 : CertTree := (.conflictDup 2 5 5 8)
theorem t98355_ok : checkTreeNode 12 85 11 [1,0,3,8,10,5,7,9,0,4,2] [] [] t98355 = true := by
  decide +kernel
def t98354 : CertTree := (.conflictDup 1 4 5 8)
theorem t98354_ok : checkTreeNode 12 85 11 [1,10,3,8,0,5,7,9,0,4,2] [] [] t98354 = true := by
  decide +kernel
def t98353 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98353_ok : checkTreeNode 12 85 11 [1,0,3,8,0,5,7,9,0,4,2] [10] [] t98353 = true := by
  decide +kernel
def t98352 : CertTree := (.conflictDup 5 7 8 11)
theorem t98352_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,10,8,9,4,2] [] [] t98352 = true := by
  decide +kernel
def t98351 : CertTree := (.conflictDup 2 4 8 10)
theorem t98351_ok : checkTreeNode 12 85 11 [1,0,3,10,7,5,0,8,9,4,2] [] [] t98351 = true := by
  decide +kernel
def t98350 : CertTree := (.conflictDup 1 3 8 10)
theorem t98350_ok : checkTreeNode 12 85 11 [1,10,3,0,7,5,0,8,9,4,2] [] [] t98350 = true := by
  decide +kernel
def t98349 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t98349_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,0,8,9,4,2] [10] [] t98349 = true := by
  decide +kernel
def t98348 : CertTree := (.conflictDup 5 7 8 10)
theorem t98348_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,9,8,10,4,2] [] [] t98348 = true := by
  decide +kernel
def t98347 : CertTree := (.conflictDup 3 5 6 8)
theorem t98347_ok : checkTreeNode 12 85 11 [1,0,3,10,7,5,9,8,0,4,2] [] [] t98347 = true := by
  decide +kernel
def t98346 : CertTree := (.conflictDup 0 3 5 7)
theorem t98346_ok : checkTreeNode 12 85 11 [1,10,3,0,7,5,9,8,0,4,2] [] [] t98346 = true := by
  decide +kernel
def t98345 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98345_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,9,8,0,4,2] [10] [] t98345 = true := by
  decide +kernel
def t98344 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(1666,p 0x10840a1082)] [])
theorem t98344_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,8,9,10,4,2] [] [] t98344 = true := by
  decide +kernel
def t98343 : CertTree := (.conflictDup 3 5 6 8)
theorem t98343_ok : checkTreeNode 12 85 11 [1,0,3,10,7,5,8,9,0,4,2] [] [] t98343 = true := by
  decide +kernel
def t98342 : CertTree := (.conflictDup 1 3 5 7)
theorem t98342_ok : checkTreeNode 12 85 11 [1,10,3,0,7,5,8,9,0,4,2] [] [] t98342 = true := by
  decide +kernel
def t98341 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98341_ok : checkTreeNode 12 85 11 [1,0,3,0,7,5,8,9,0,4,2] [10] [] t98341 = true := by
  decide +kernel
def t98340 : CertTree := (.branch false t136930 [(1,t136931),(4,t136932),(8,t136933)])
theorem t98340_ok : checkTreeNode 12 85 11 [1,0,3,7,0,5,9,8,0,4,2] [] [] t98340 = true := by
  dsimp only [t98340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136930_ok,t136931_ok,t136932_ok,t136933_ok]
  decide +kernel
def t98339 : CertTree := (.branch false t136926 [(1,t136927),(4,t136928),(8,t136929)])
theorem t98339_ok : checkTreeNode 12 85 11 [1,0,3,7,0,5,8,9,0,4,2] [] [] t98339 = true := by
  dsimp only [t98339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136926_ok,t136927_ok,t136928_ok,t136929_ok]
  decide +kernel
def t60547 : CertTree := (.conflictDup 6 8 8 11)
theorem t60547_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,8,7,9,4,2] [] [] t60547 = true := by
  decide +kernel
def t60546 : CertTree := (.branch false t98386 [(1,t98387),(3,t98388),(8,t98389)])
theorem t60546_ok : checkTreeNode 12 85 10 [1,0,3,0,9,5,8,7,0,4,2] [] [] t60546 = true := by
  dsimp only [t60546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98386_ok,t98387_ok,t98388_ok,t98389_ok]
  decide +kernel
def t60545 : CertTree := (.branch false t98382 [(1,t98383),(4,t98384),(8,t98385)])
theorem t60545_ok : checkTreeNode 12 85 10 [1,0,3,9,0,5,8,7,0,4,2] [] [] t60545 = true := by
  dsimp only [t60545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98382_ok,t98383_ok,t98384_ok,t98385_ok]
  decide +kernel
def t60544 : CertTree := (.conflictDup 0 3 5 7)
theorem t60544_ok : checkTreeNode 12 85 10 [1,9,3,0,0,5,8,7,0,4,2] [] [] t60544 = true := by
  decide +kernel
def t60543 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60543_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,8,7,0,4,2] [9] [] t60543 = true := by
  decide +kernel
def t60542 : CertTree := (.conflictDup 4 6 8 10)
theorem t60542_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,0,7,9,4,2] [] [] t60542 = true := by
  decide +kernel
def t60541 : CertTree := (.branch false t98378 [(1,t98379),(3,t98380),(8,t98381)])
theorem t60541_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,9,7,0,4,2] [] [] t60541 = true := by
  dsimp only [t60541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98378_ok,t98379_ok,t98380_ok,t98381_ok]
  decide +kernel
def t60540 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60540_ok : checkTreeNode 12 85 10 [1,0,3,9,8,5,0,7,0,4,2] [] [] t60540 = true := by
  decide +kernel
def t60539 : CertTree := (.conflictDup 0 3 4 6)
theorem t60539_ok : checkTreeNode 12 85 10 [1,9,3,0,8,5,0,7,0,4,2] [] [] t60539 = true := by
  decide +kernel
def t60538 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60538_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,0,7,0,4,2] [9] [] t60538 = true := by
  decide +kernel
def t60537 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t60537_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,0,7,9,4,2] [] [] t60537 = true := by
  decide +kernel
def t60536 : CertTree := (.branch false t98374 [(1,t98375),(4,t98376),(8,t98377)])
theorem t60536_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,9,7,0,4,2] [] [] t60536 = true := by
  dsimp only [t60536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98374_ok,t98375_ok,t98376_ok,t98377_ok]
  decide +kernel
def t60535 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t60535_ok : checkTreeNode 12 85 10 [1,0,3,8,9,5,0,7,0,4,2] [] [] t60535 = true := by
  decide +kernel
def t60534 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t60534_ok : checkTreeNode 12 85 10 [1,9,3,8,0,5,0,7,0,4,2] [] [] t60534 = true := by
  decide +kernel
def t60533 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60533_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,0,7,0,4,2] [9] [] t60533 = true := by
  decide +kernel
def t60532 : CertTree := (.branch false t98369 [(3,t98370),(4,t98371),(6,t98372),(8,t98373)])
theorem t60532_ok : checkTreeNode 12 85 10 [1,8,3,0,0,5,0,7,0,4,2] [] [] t60532 = true := by
  dsimp only [t60532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98369_ok,t98370_ok,t98371_ok,t98372_ok,t98373_ok]
  decide +kernel
def t60531 : CertTree := (.conflictDup 6 8 8 11)
theorem t60531_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,8,9,4,2] [] [] t60531 = true := by
  decide +kernel
def t60530 : CertTree := (.branch false t98365 [(1,t98366),(3,t98367),(8,t98368)])
theorem t60530_ok : checkTreeNode 12 85 10 [1,0,3,0,9,5,7,8,0,4,2] [] [] t60530 = true := by
  dsimp only [t60530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98365_ok,t98366_ok,t98367_ok,t98368_ok]
  decide +kernel
def t60529 : CertTree := (.conflictDup 2 4 5 7)
theorem t60529_ok : checkTreeNode 12 85 10 [1,0,3,9,0,5,7,8,0,4,2] [] [] t60529 = true := by
  decide +kernel
def t60528 : CertTree := (.conflictDup 1 3 5 7)
theorem t60528_ok : checkTreeNode 12 85 10 [1,9,3,0,0,5,7,8,0,4,2] [] [] t60528 = true := by
  decide +kernel
def t60527 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60527_ok : checkTreeNode 12 85 10 [1,0,3,0,0,5,7,8,0,4,2] [9] [] t60527 = true := by
  decide +kernel
def t60526 : CertTree := (.conflictDup 4 6 8 10)
theorem t60526_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,7,0,9,4,2] [] [] t60526 = true := by
  decide +kernel
def t60525 : CertTree := (.branch false t98361 [(1,t98362),(3,t98363),(8,t98364)])
theorem t60525_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,7,9,0,4,2] [] [] t60525 = true := by
  dsimp only [t60525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98361_ok,t98362_ok,t98363_ok,t98364_ok]
  decide +kernel
def t60524 : CertTree := (.conflictDup 2 4 5 7)
theorem t60524_ok : checkTreeNode 12 85 10 [1,0,3,9,8,5,7,0,0,4,2] [] [] t60524 = true := by
  decide +kernel
def t60523 : CertTree := (.conflictDup 1 3 5 7)
theorem t60523_ok : checkTreeNode 12 85 10 [1,9,3,0,8,5,7,0,0,4,2] [] [] t60523 = true := by
  decide +kernel
def t60522 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60522_ok : checkTreeNode 12 85 10 [1,0,3,0,8,5,7,0,0,4,2] [9] [] t60522 = true := by
  decide +kernel
def t60521 : CertTree := (.branch false t98357 [(1,t98358),(4,t98359),(7,t98360)])
theorem t60521_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,7,0,9,4,2] [] [] t60521 = true := by
  dsimp only [t60521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98357_ok,t98358_ok,t98359_ok,t98360_ok]
  decide +kernel
def t60520 : CertTree := (.branch false t98353 [(1,t98354),(4,t98355),(8,t98356)])
theorem t60520_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,7,9,0,4,2] [] [] t60520 = true := by
  dsimp only [t60520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98353_ok,t98354_ok,t98355_ok,t98356_ok]
  decide +kernel
def t60519 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60519_ok : checkTreeNode 12 85 10 [1,0,3,8,9,5,7,0,0,4,2] [] [] t60519 = true := by
  decide +kernel
def t60518 : CertTree := (.conflictDup 1 3 5 7)
theorem t60518_ok : checkTreeNode 12 85 10 [1,9,3,8,0,5,7,0,0,4,2] [] [] t60518 = true := by
  decide +kernel
def t60517 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t60517_ok : checkTreeNode 12 85 10 [1,0,3,8,0,5,7,0,0,4,2] [9] [] t60517 = true := by
  decide +kernel
def t60516 : CertTree := (.branch false t98349 [(1,t98350),(3,t98351),(6,t98352)])
theorem t60516_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,8,9,4,2] [] [] t60516 = true := by
  dsimp only [t60516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98349_ok,t98350_ok,t98351_ok,t98352_ok]
  decide +kernel
def t60515 : CertTree := (.branch false t98345 [(1,t98346),(3,t98347),(8,t98348)])
theorem t60515_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,9,8,0,4,2] [] [] t60515 = true := by
  dsimp only [t60515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98345_ok,t98346_ok,t98347_ok,t98348_ok]
  decide +kernel
def t60514 : CertTree := (.conflictDup 2 4 4 6)
theorem t60514_ok : checkTreeNode 12 85 10 [1,0,3,9,7,5,0,8,0,4,2] [] [] t60514 = true := by
  decide +kernel
def t60513 : CertTree := (.conflictDup 1 3 4 6)
theorem t60513_ok : checkTreeNode 12 85 10 [1,9,3,0,7,5,0,8,0,4,2] [] [] t60513 = true := by
  decide +kernel
def t60512 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60512_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,0,8,0,4,2] [9] [] t60512 = true := by
  decide +kernel
def t60511 : CertTree := (.conflictDup 5 7 8 10)
theorem t60511_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,8,0,9,4,2] [] [] t60511 = true := by
  decide +kernel
def t60510 : CertTree := (.branch false t98341 [(1,t98342),(3,t98343),(8,t98344)])
theorem t60510_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,8,9,0,4,2] [] [] t60510 = true := by
  dsimp only [t60510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98341_ok,t98342_ok,t98343_ok,t98344_ok]
  decide +kernel
def t60509 : CertTree := (.conflictDup 2 4 4 6)
theorem t60509_ok : checkTreeNode 12 85 10 [1,0,3,9,7,5,8,0,0,4,2] [] [] t60509 = true := by
  decide +kernel
def t60508 : CertTree := (.conflictDup 0 3 5 7)
theorem t60508_ok : checkTreeNode 12 85 10 [1,9,3,0,7,5,8,0,0,4,2] [] [] t60508 = true := by
  decide +kernel
def t60507 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60507_ok : checkTreeNode 12 85 10 [1,0,3,0,7,5,8,0,0,4,2] [9] [] t60507 = true := by
  decide +kernel
def t60506 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t60506_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,0,9,8,4,2] [] [] t60506 = true := by
  decide +kernel
def t60505 : CertTree := (.conflictDup 5 7 8 11)
theorem t60505_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,9,0,8,4,2] [] [] t60505 = true := by
  decide +kernel
def t60504 : CertTree := (.conflictDup 4 6 8 11)
theorem t60504_ok : checkTreeNode 12 85 10 [1,0,3,7,9,5,0,0,8,4,2] [] [] t60504 = true := by
  decide +kernel
def t60503 : CertTree := (.conflictDup 1 3 8 10)
theorem t60503_ok : checkTreeNode 12 85 10 [1,9,3,7,0,5,0,0,8,4,2] [] [] t60503 = true := by
  decide +kernel
def t60502 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t60502_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,0,0,8,4,2] [9] [] t60502 = true := by
  decide +kernel
def t60501 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t60501_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,0,8,9,4,2] [] [] t60501 = true := by
  decide +kernel
def t60500 : CertTree := (.advance 2 4 t98340)
theorem t60500_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,9,8,0,4,2] [] [] t60500 = true := by
  dsimp only [t60500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98340_ok]
  decide +kernel
def t60499 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t60499_ok : checkTreeNode 12 85 10 [1,0,3,7,9,5,0,8,0,4,2] [] [] t60499 = true := by
  decide +kernel
def t60498 : CertTree := (.conflictDup 0 2 2 4)
theorem t60498_ok : checkTreeNode 12 85 10 [1,9,3,7,0,5,0,8,0,4,2] [] [] t60498 = true := by
  decide +kernel
def t60497 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60497_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,0,8,0,4,2] [9] [] t60497 = true := by
  decide +kernel
def t60496 : CertTree := (.conflictDup 5 7 8 10)
theorem t60496_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,8,0,9,4,2] [] [] t60496 = true := by
  decide +kernel
def t60495 : CertTree := (.advance 2 4 t98339)
theorem t60495_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,8,9,0,4,2] [] [] t60495 = true := by
  dsimp only [t60495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98339_ok]
  decide +kernel
def t60494 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60494_ok : checkTreeNode 12 85 10 [1,0,3,7,9,5,8,0,0,4,2] [] [] t60494 = true := by
  decide +kernel
def t60493 : CertTree := (.conflictDup 0 3 5 7)
theorem t60493_ok : checkTreeNode 12 85 10 [1,9,3,7,0,5,8,0,0,4,2] [] [] t60493 = true := by
  decide +kernel
def t60492 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t60492_ok : checkTreeNode 12 85 10 [1,0,3,7,0,5,8,0,0,4,2] [9] [] t60492 = true := by
  decide +kernel
def t32139 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t32139_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,8,7,4,2] [] [] t32139 = true := by
  decide +kernel
def t32138 : CertTree := (.conflictDup 5 7 8 11)
theorem t32138_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,8,0,7,4,2] [] [] t32138 = true := by
  decide +kernel
def t32137 : CertTree := (.conflictDup 4 6 8 11)
theorem t32137_ok : checkTreeNode 12 85 9 [1,0,3,0,8,5,0,0,7,4,2] [] [] t32137 = true := by
  decide +kernel
def t32136 : CertTree := (.conflictDup 2 4 8 10)
theorem t32136_ok : checkTreeNode 12 85 9 [1,0,3,8,0,5,0,0,7,4,2] [] [] t32136 = true := by
  decide +kernel
def t32135 : CertTree := (.conflictDup 1 3 8 10)
theorem t32135_ok : checkTreeNode 12 85 9 [1,8,3,0,0,5,0,0,7,4,2] [] [] t32135 = true := by
  decide +kernel
def t32134 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t32134_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,0,7,4,2] [8] [] t32134 = true := by
  decide +kernel
def t32133 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t32133_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,7,8,4,2] [] [] t32133 = true := by
  decide +kernel
def t32132 : CertTree := (.branch false t60543 [(1,t60544),(3,t60545),(4,t60546),(8,t60547)])
theorem t32132_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,8,7,0,4,2] [] [] t32132 = true := by
  dsimp only [t32132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60543_ok,t60544_ok,t60545_ok,t60546_ok,t60547_ok]
  decide +kernel
def t32131 : CertTree := (.branch false t60538 [(1,t60539),(3,t60540),(6,t60541),(8,t60542)])
theorem t32131_ok : checkTreeNode 12 85 9 [1,0,3,0,8,5,0,7,0,4,2] [] [] t32131 = true := by
  dsimp only [t32131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60538_ok,t60539_ok,t60540_ok,t60541_ok,t60542_ok]
  decide +kernel
def t32130 : CertTree := (.branch false t60533 [(1,t60534),(4,t60535),(6,t60536),(8,t60537)])
theorem t32130_ok : checkTreeNode 12 85 9 [1,0,3,8,0,5,0,7,0,4,2] [] [] t32130 = true := by
  dsimp only [t32130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60533_ok,t60534_ok,t60535_ok,t60536_ok,t60537_ok]
  decide +kernel
def t32129 : CertTree := (.advance 0 2 t60532)
theorem t32129_ok : checkTreeNode 12 85 9 [1,8,3,0,0,5,0,7,0,4,2] [] [] t32129 = true := by
  dsimp only [t32129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60532_ok]
  decide +kernel
def t32128 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32128_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,0,7,0,4,2] [8] [] t32128 = true := by
  decide +kernel
def t32127 : CertTree := (.conflictDup 5 7 8 10)
theorem t32127_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,7,0,8,4,2] [] [] t32127 = true := by
  decide +kernel
def t32126 : CertTree := (.branch false t60527 [(1,t60528),(3,t60529),(4,t60530),(8,t60531)])
theorem t32126_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,7,8,0,4,2] [] [] t32126 = true := by
  dsimp only [t32126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60527_ok,t60528_ok,t60529_ok,t60530_ok,t60531_ok]
  decide +kernel
def t32125 : CertTree := (.branch false t60522 [(1,t60523),(3,t60524),(7,t60525),(8,t60526)])
theorem t32125_ok : checkTreeNode 12 85 9 [1,0,3,0,8,5,7,0,0,4,2] [] [] t32125 = true := by
  dsimp only [t32125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60522_ok,t60523_ok,t60524_ok,t60525_ok,t60526_ok]
  decide +kernel
def t32124 : CertTree := (.branch false t60517 [(1,t60518),(4,t60519),(7,t60520),(8,t60521)])
theorem t32124_ok : checkTreeNode 12 85 9 [1,0,3,8,0,5,7,0,0,4,2] [] [] t32124 = true := by
  dsimp only [t32124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60517_ok,t60518_ok,t60519_ok,t60520_ok,t60521_ok]
  decide +kernel
def t32123 : CertTree := (.conflictDup 0 3 5 7)
theorem t32123_ok : checkTreeNode 12 85 9 [1,8,3,0,0,5,7,0,0,4,2] [] [] t32123 = true := by
  decide +kernel
def t32122 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t32122_ok : checkTreeNode 12 85 9 [1,0,3,0,0,5,7,0,0,4,2] [8] [] t32122 = true := by
  decide +kernel
def t32121 : CertTree := (.conflictDup 4 6 8 10)
theorem t32121_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,0,0,8,4,2] [] [] t32121 = true := by
  decide +kernel
def t32120 : CertTree := (.branch false t60512 [(1,t60513),(3,t60514),(6,t60515),(8,t60516)])
theorem t32120_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,0,8,0,4,2] [] [] t32120 = true := by
  dsimp only [t32120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60512_ok,t60513_ok,t60514_ok,t60515_ok,t60516_ok]
  decide +kernel
def t32119 : CertTree := (.branch false t60507 [(1,t60508),(3,t60509),(7,t60510),(8,t60511)])
theorem t32119_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,8,0,0,4,2] [] [] t32119 = true := by
  dsimp only [t32119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60507_ok,t60508_ok,t60509_ok,t60510_ok,t60511_ok]
  decide +kernel
def t32118 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t32118_ok : checkTreeNode 12 85 9 [1,0,3,8,7,5,0,0,0,4,2] [] [] t32118 = true := by
  decide +kernel
def t32117 : CertTree := (.conflictDup 0 3 4 6)
theorem t32117_ok : checkTreeNode 12 85 9 [1,8,3,0,7,5,0,0,0,4,2] [] [] t32117 = true := by
  decide +kernel
def t32116 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t32116_ok : checkTreeNode 12 85 9 [1,0,3,0,7,5,0,0,0,4,2] [8] [] t32116 = true := by
  decide +kernel
def t32115 : CertTree := (.branch false t60502 [(1,t60503),(4,t60504),(6,t60505),(7,t60506)])
theorem t32115_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,0,0,8,4,2] [] [] t32115 = true := by
  dsimp only [t32115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60502_ok,t60503_ok,t60504_ok,t60505_ok,t60506_ok]
  decide +kernel
def t32114 : CertTree := (.branch false t60497 [(1,t60498),(4,t60499),(6,t60500),(8,t60501)])
theorem t32114_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,0,8,0,4,2] [] [] t32114 = true := by
  dsimp only [t32114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60497_ok,t60498_ok,t60499_ok,t60500_ok,t60501_ok]
  decide +kernel
def t32113 : CertTree := (.branch false t60492 [(1,t60493),(4,t60494),(7,t60495),(8,t60496)])
theorem t32113_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,8,0,0,4,2] [] [] t32113 = true := by
  dsimp only [t32113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60492_ok,t60493_ok,t60494_ok,t60495_ok,t60496_ok]
  decide +kernel
def t32112 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t32112_ok : checkTreeNode 12 85 9 [1,0,3,7,8,5,0,0,0,4,2] [] [] t32112 = true := by
  decide +kernel
def t32111 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t32111_ok : checkTreeNode 12 85 9 [1,8,3,7,0,5,0,0,0,4,2] [] [] t32111 = true := by
  decide +kernel
def t32110 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t32110_ok : checkTreeNode 12 85 9 [1,0,3,7,0,5,0,0,0,4,2] [8] [] t32110 = true := by
  decide +kernel
def t16123 : CertTree := (.branch false t32134 [(1,t32135),(3,t32136),(4,t32137),(6,t32138),(7,t32139)])
theorem t16123_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,0,7,4,2] [] [] t16123 = true := by
  dsimp only [t16123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32134_ok,t32135_ok,t32136_ok,t32137_ok,t32138_ok,t32139_ok]
  decide +kernel
def t16122 : CertTree := (.branch false t32128 [(1,t32129),(3,t32130),(4,t32131),(6,t32132),(8,t32133)])
theorem t16122_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,7,0,4,2] [] [] t16122 = true := by
  dsimp only [t16122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32128_ok,t32129_ok,t32130_ok,t32131_ok,t32132_ok,t32133_ok]
  decide +kernel
def t16121 : CertTree := (.branch false t32122 [(1,t32123),(3,t32124),(4,t32125),(7,t32126),(8,t32127)])
theorem t16121_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,7,0,0,4,2] [] [] t16121 = true := by
  dsimp only [t16121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32122_ok,t32123_ok,t32124_ok,t32125_ok,t32126_ok,t32127_ok]
  decide +kernel
def t16120 : CertTree := (.branch false t32116 [(1,t32117),(3,t32118),(6,t32119),(7,t32120),(8,t32121)])
theorem t16120_ok : checkTreeNode 12 85 8 [1,0,3,0,7,5,0,0,0,4,2] [] [] t16120 = true := by
  dsimp only [t16120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32116_ok,t32117_ok,t32118_ok,t32119_ok,t32120_ok,t32121_ok]
  decide +kernel
def t16119 : CertTree := (.branch false t32110 [(1,t32111),(4,t32112),(6,t32113),(7,t32114),(8,t32115)])
theorem t16119_ok : checkTreeNode 12 85 8 [1,0,3,7,0,5,0,0,0,4,2] [] [] t16119 = true := by
  dsimp only [t16119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32110_ok,t32111_ok,t32112_ok,t32113_ok,t32114_ok,t32115_ok]
  decide +kernel
def t16118 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t16118_ok : checkTreeNode 12 85 8 [1,7,3,0,0,5,0,0,0,4,2] [] [] t16118 = true := by
  decide +kernel
def t16117 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t16117_ok : checkTreeNode 12 85 8 [1,0,3,0,0,5,0,0,0,4,2] [7] [] t16117 = true := by
  decide +kernel
def t7435 : CertTree := (.branch false t16117 [(1,t16118),(3,t16119),(4,t16120),(6,t16121),(7,t16122),(8,t16123)])
theorem t7435_ok : checkTreeNode 12 85 7 [1,0,3,0,0,5,0,0,0,4,2] [] [] t7435 = true := by
  dsimp only [t7435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16117_ok,t16118_ok,t16119_ok,t16120_ok,t16121_ok,t16122_ok,t16123_ok]
  decide +kernel
def t2892 : CertTree := (.advance 9 11 t7435)
theorem t2892_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,0,0,0,4,2] [] [] t2892 = true := by
  dsimp only [t2892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7435_ok]
  decide +kernel
end Pure12L85
