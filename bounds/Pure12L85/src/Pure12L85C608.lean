import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210750 : CertTree := (.conflictDup 2 5 8 11)
theorem t210750_ok : checkTreeNode 12 85 17 [1,10,4,8,9,0,7,6,16,3,2] [] [] t210750 = true := by
  decide +kernel
def t210749 : CertTree := (.conflictDup 0 4 5 7)
theorem t210749_ok : checkTreeNode 12 85 17 [1,10,4,8,9,16,7,6,0,3,2] [] [] t210749 = true := by
  decide +kernel
def t210748 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t210748_ok : checkTreeNode 12 85 17 [1,10,4,8,9,0,7,6,0,3,2] [16] [] t210748 = true := by
  decide +kernel
def t209817 : CertTree := (.branch false t210748 [(5,t210749),(8,t210750)])
theorem t209817_ok : checkTreeNode 12 85 16 [1,10,4,8,9,0,7,6,0,3,2] [] [] t209817 = true := by
  dsimp only [t209817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210748_ok,t210749_ok,t210750_ok]
  decide +kernel
def t209816 : CertTree := (.conflictDup 5 7 8 10)
theorem t209816_ok : checkTreeNode 12 85 16 [1,9,4,8,0,7,11,6,15,3,2] [] [] t209816 = true := by
  decide +kernel
def t209815 : CertTree := (.conflictDup 0 4 4 6)
theorem t209815_ok : checkTreeNode 12 85 16 [1,9,4,8,15,7,11,6,0,3,2] [] [] t209815 = true := by
  decide +kernel
def t209814 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209814_ok : checkTreeNode 12 85 16 [1,9,4,8,0,7,11,6,0,3,2] [15] [] t209814 = true := by
  decide +kernel
def t209813 : CertTree := (.conflictDup 5 7 8 10)
theorem t209813_ok : checkTreeNode 12 85 16 [1,8,4,10,0,7,11,6,15,3,2] [] [] t209813 = true := by
  decide +kernel
def t209812 : CertTree := (.conflictDup 1 4 4 6)
theorem t209812_ok : checkTreeNode 12 85 16 [1,8,4,10,15,7,11,6,0,3,2] [] [] t209812 = true := by
  decide +kernel
def t209811 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209811_ok : checkTreeNode 12 85 16 [1,8,4,10,0,7,11,6,0,3,2] [15] [] t209811 = true := by
  decide +kernel
def t209810 : CertTree := (.conflictDup 2 4 8 11)
theorem t209810_ok : checkTreeNode 12 85 16 [1,8,4,15,7,11,10,6,14,3,2] [] [] t209810 = true := by
  decide +kernel
def t209809 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209809_ok : checkTreeNode 12 85 16 [1,8,4,0,7,11,10,6,14,3,2] [15] [] t209809 = true := by
  decide +kernel
def t206482 : CertTree := (.advance 0 3 t209817)
theorem t206482_ok : checkTreeNode 12 85 15 [1,10,4,8,9,0,7,6,0,3,2] [] [] t206482 = true := by
  dsimp only [t206482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209817_ok]
  decide +kernel
def t206481 : CertTree := (.branch false t209814 [(4,t209815),(8,t209816)])
theorem t206481_ok : checkTreeNode 12 85 15 [1,9,4,8,0,7,11,6,0,3,2] [] [] t206481 = true := by
  dsimp only [t206481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209814_ok,t209815_ok,t209816_ok]
  decide +kernel
def t206480 : CertTree := (.conflictDup 5 7 8 10)
theorem t206480_ok : checkTreeNode 12 85 15 [1,8,4,0,11,7,10,6,14,3,2] [] [] t206480 = true := by
  decide +kernel
def t206479 : CertTree := (.conflictDup 2 4 4 6)
theorem t206479_ok : checkTreeNode 12 85 15 [1,8,4,14,11,7,10,6,0,3,2] [] [] t206479 = true := by
  decide +kernel
def t206478 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206478_ok : checkTreeNode 12 85 15 [1,8,4,0,11,7,10,6,0,3,2] [14] [] t206478 = true := by
  decide +kernel
def t206477 : CertTree := (.conflictDup 4 6 8 10)
theorem t206477_ok : checkTreeNode 12 85 15 [1,8,4,11,10,7,0,6,14,3,2] [] [] t206477 = true := by
  decide +kernel
def t206476 : CertTree := (.conflictDup 3 5 5 7)
theorem t206476_ok : checkTreeNode 12 85 15 [1,8,4,11,10,7,14,6,0,3,2] [] [] t206476 = true := by
  decide +kernel
def t206475 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206475_ok : checkTreeNode 12 85 15 [1,8,4,11,10,7,0,6,0,3,2] [14] [] t206475 = true := by
  decide +kernel
def t206474 : CertTree := (.branch false t209811 [(4,t209812),(8,t209813)])
theorem t206474_ok : checkTreeNode 12 85 15 [1,8,4,10,0,7,11,6,0,3,2] [] [] t206474 = true := by
  dsimp only [t206474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209811_ok,t209812_ok,t209813_ok]
  decide +kernel
def t206473 : CertTree := (.branch false t209809 [(3,t209810)])
theorem t206473_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,10,6,14,3,2] [] [] t206473 = true := by
  dsimp only [t206473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209809_ok,t209810_ok]
  decide +kernel
def t206472 : CertTree := (.conflictDup 0 4 5 8)
theorem t206472_ok : checkTreeNode 12 85 15 [1,8,4,14,7,11,10,6,0,3,2] [] [] t206472 = true := by
  decide +kernel
def t206471 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206471_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,10,6,0,3,2] [14] [] t206471 = true := by
  decide +kernel
def t206470 : CertTree := (.conflictDup 1 4 7 10)
theorem t206470_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,10,6,14,3,2] [] [] t206470 = true := by
  decide +kernel
def t206469 : CertTree := (.conflictDup 1 5 5 8)
theorem t206469_ok : checkTreeNode 12 85 15 [1,8,4,11,7,14,10,6,0,3,2] [] [] t206469 = true := by
  decide +kernel
def t206468 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206468_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,10,6,0,3,2] [14] [] t206468 = true := by
  decide +kernel
def t206467 : CertTree := (.conflictDup 5 7 8 11)
theorem t206467_ok : checkTreeNode 12 85 15 [1,7,4,0,13,9,10,6,14,3,2] [] [] t206467 = true := by
  decide +kernel
def t206466 : CertTree := (.conflictDup 1 4 5 8)
theorem t206466_ok : checkTreeNode 12 85 15 [1,7,4,14,13,9,10,6,0,3,2] [] [] t206466 = true := by
  decide +kernel
def t206465 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206465_ok : checkTreeNode 12 85 15 [1,7,4,0,13,9,10,6,0,3,2] [14] [] t206465 = true := by
  decide +kernel
def t206464 : CertTree := (.conflictDup 4 6 8 11)
theorem t206464_ok : checkTreeNode 12 85 15 [1,7,4,13,10,9,0,6,14,3,2] [] [] t206464 = true := by
  decide +kernel
def t206463 : CertTree := (.conflictDup 3 5 5 7)
theorem t206463_ok : checkTreeNode 12 85 15 [1,7,4,13,10,9,14,6,0,3,2] [] [] t206463 = true := by
  decide +kernel
def t206462 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206462_ok : checkTreeNode 12 85 15 [1,7,4,13,10,9,0,6,0,3,2] [14] [] t206462 = true := by
  decide +kernel
def t206461 : CertTree := (.conflictDup 5 7 7 10)
theorem t206461_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,10,6,14,3,2] [] [] t206461 = true := by
  decide +kernel
def t206460 : CertTree := (.conflictDup 3 5 5 7)
theorem t206460_ok : checkTreeNode 12 85 15 [1,7,4,14,9,13,10,6,0,3,2] [] [] t206460 = true := by
  decide +kernel
def t206459 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206459_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,10,6,0,3,2] [14] [] t206459 = true := by
  decide +kernel
def t206458 : CertTree := (.conflictDup 2 4 8 10)
theorem t206458_ok : checkTreeNode 12 85 15 [1,7,4,13,9,0,10,6,14,3,2] [] [] t206458 = true := by
  decide +kernel
def t206457 : CertTree := (.conflictDup 1 4 5 7)
theorem t206457_ok : checkTreeNode 12 85 15 [1,7,4,13,9,14,10,6,0,3,2] [] [] t206457 = true := by
  decide +kernel
def t206456 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206456_ok : checkTreeNode 12 85 15 [1,7,4,13,9,0,10,6,0,3,2] [14] [] t206456 = true := by
  decide +kernel
def t206455 : CertTree := (.conflictDup 4 6 8 11)
theorem t206455_ok : checkTreeNode 12 85 15 [1,7,4,13,9,10,0,6,14,3,2] [] [] t206455 = true := by
  decide +kernel
def t206454 : CertTree := (.conflictDup 1 4 5 7)
theorem t206454_ok : checkTreeNode 12 85 15 [1,7,4,13,9,10,14,6,0,3,2] [] [] t206454 = true := by
  decide +kernel
def t206453 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206453_ok : checkTreeNode 12 85 15 [1,7,4,13,9,10,0,6,0,3,2] [14] [] t206453 = true := by
  decide +kernel
def t197030 : CertTree := (.advance 1 3 t206482)
theorem t197030_ok : checkTreeNode 12 85 14 [1,10,4,8,9,0,7,6,0,3,2] [] [] t197030 = true := by
  dsimp only [t197030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206482_ok]
  decide +kernel
def t197029 : CertTree := (.advance 0 3 t206481)
theorem t197029_ok : checkTreeNode 12 85 14 [1,9,4,8,0,7,11,6,0,3,2] [] [] t197029 = true := by
  dsimp only [t197029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206481_ok]
  decide +kernel
def t197028 : CertTree := (.branch false t206478 [(3,t206479),(8,t206480)])
theorem t197028_ok : checkTreeNode 12 85 14 [1,8,4,0,11,7,10,6,0,3,2] [] [] t197028 = true := by
  dsimp only [t197028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206478_ok,t206479_ok,t206480_ok]
  decide +kernel
def t197027 : CertTree := (.branch false t206475 [(6,t206476),(8,t206477)])
theorem t197027_ok : checkTreeNode 12 85 14 [1,8,4,11,10,7,0,6,0,3,2] [] [] t197027 = true := by
  dsimp only [t197027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206475_ok,t206476_ok,t206477_ok]
  decide +kernel
def t197026 : CertTree := (.advance 2 4 t206474)
theorem t197026_ok : checkTreeNode 12 85 14 [1,8,4,10,0,7,11,6,0,3,2] [] [] t197026 = true := by
  dsimp only [t197026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206474_ok]
  decide +kernel
def t197025 : CertTree := (.branch false t206471 [(3,t206472),(8,t206473)])
theorem t197025_ok : checkTreeNode 12 85 14 [1,8,4,0,7,11,10,6,0,3,2] [] [] t197025 = true := by
  dsimp only [t197025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206471_ok,t206472_ok,t206473_ok]
  decide +kernel
def t197024 : CertTree := (.branch false t206468 [(5,t206469),(8,t206470)])
theorem t197024_ok : checkTreeNode 12 85 14 [1,8,4,11,7,0,10,6,0,3,2] [] [] t197024 = true := by
  dsimp only [t197024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206468_ok,t206469_ok,t206470_ok]
  decide +kernel
def t197023 : CertTree := (.conflictDup 6 8 8 10)
theorem t197023_ok : checkTreeNode 12 85 14 [1,7,4,0,0,9,10,6,13,3,2] [] [] t197023 = true := by
  decide +kernel
def t197022 : CertTree := (.branch false t206465 [(3,t206466),(8,t206467)])
theorem t197022_ok : checkTreeNode 12 85 14 [1,7,4,0,13,9,10,6,0,3,2] [] [] t197022 = true := by
  dsimp only [t197022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206465_ok,t206466_ok,t206467_ok]
  decide +kernel
def t197021 : CertTree := (.conflictDup 0 4 5 8)
theorem t197021_ok : checkTreeNode 12 85 14 [1,7,4,13,0,9,10,6,0,3,2] [] [] t197021 = true := by
  decide +kernel
def t197020 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t197020_ok : checkTreeNode 12 85 14 [1,7,4,0,0,9,10,6,0,3,2] [13] [] t197020 = true := by
  decide +kernel
def t197019 : CertTree := (.conflictDup 4 6 7 9)
theorem t197019_ok : checkTreeNode 12 85 14 [1,7,4,0,10,9,0,6,13,3,2] [] [] t197019 = true := by
  decide +kernel
def t197018 : CertTree := (.conflictDup 4 6 6 8)
theorem t197018_ok : checkTreeNode 12 85 14 [1,7,4,0,10,9,13,6,0,3,2] [] [] t197018 = true := by
  decide +kernel
def t197017 : CertTree := (.branch false t206462 [(6,t206463),(8,t206464)])
theorem t197017_ok : checkTreeNode 12 85 14 [1,7,4,13,10,9,0,6,0,3,2] [] [] t197017 = true := by
  dsimp only [t197017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206462_ok,t206463_ok,t206464_ok]
  decide +kernel
def t197016 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t197016_ok : checkTreeNode 12 85 14 [1,7,4,0,10,9,0,6,0,3,2] [13] [] t197016 = true := by
  decide +kernel
def t197015 : CertTree := (.conflictDup 6 8 8 10)
theorem t197015_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,10,6,13,3,2] [] [] t197015 = true := by
  decide +kernel
def t197014 : CertTree := (.branch false t206459 [(3,t206460),(8,t206461)])
theorem t197014_ok : checkTreeNode 12 85 14 [1,7,4,0,9,13,10,6,0,3,2] [] [] t197014 = true := by
  dsimp only [t197014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206459_ok,t206460_ok,t206461_ok]
  decide +kernel
def t197013 : CertTree := (.branch false t206456 [(5,t206457),(8,t206458)])
theorem t197013_ok : checkTreeNode 12 85 14 [1,7,4,13,9,0,10,6,0,3,2] [] [] t197013 = true := by
  dsimp only [t197013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206456_ok,t206457_ok,t206458_ok]
  decide +kernel
def t197012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t197012_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,10,6,0,3,2] [13] [] t197012 = true := by
  decide +kernel
def t197011 : CertTree := (.conflictDup 4 6 7 9)
theorem t197011_ok : checkTreeNode 12 85 14 [1,7,4,0,9,10,0,6,13,3,2] [] [] t197011 = true := by
  decide +kernel
def t197010 : CertTree := (.conflictDup 4 6 6 8)
theorem t197010_ok : checkTreeNode 12 85 14 [1,7,4,0,9,10,13,6,0,3,2] [] [] t197010 = true := by
  decide +kernel
def t197009 : CertTree := (.branch false t206453 [(6,t206454),(8,t206455)])
theorem t197009_ok : checkTreeNode 12 85 14 [1,7,4,13,9,10,0,6,0,3,2] [] [] t197009 = true := by
  dsimp only [t197009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206453_ok,t206454_ok,t206455_ok]
  decide +kernel
def t197008 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t197008_ok : checkTreeNode 12 85 14 [1,7,4,0,9,10,0,6,0,3,2] [13] [] t197008 = true := by
  decide +kernel
def t177067 : CertTree := (.conflictDup 4 6 8 11)
theorem t177067_ok : checkTreeNode 12 85 13 [1,10,4,0,8,9,7,6,12,3,2] [] [] t177067 = true := by
  decide +kernel
def t177066 : CertTree := (.conflictDup 2 4 5 7)
theorem t177066_ok : checkTreeNode 12 85 13 [1,10,4,12,8,9,7,6,0,3,2] [] [] t177066 = true := by
  decide +kernel
def t177065 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177065_ok : checkTreeNode 12 85 13 [1,10,4,0,8,9,7,6,0,3,2] [12] [] t177065 = true := by
  decide +kernel
def t177064 : CertTree := (.advance 6 8 t197030)
theorem t177064_ok : checkTreeNode 12 85 13 [1,10,4,8,9,0,7,6,0,3,2] [] [] t177064 = true := by
  dsimp only [t177064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197030_ok]
  decide +kernel
def t177063 : CertTree := (.conflictDup 6 8 8 11)
theorem t177063_ok : checkTreeNode 12 85 13 [1,9,4,0,8,7,11,6,12,3,2] [] [] t177063 = true := by
  decide +kernel
def t177062 : CertTree := (.conflictDup 2 5 5 8)
theorem t177062_ok : checkTreeNode 12 85 13 [1,9,4,12,8,7,11,6,0,3,2] [] [] t177062 = true := by
  decide +kernel
def t177061 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177061_ok : checkTreeNode 12 85 13 [1,9,4,0,8,7,11,6,0,3,2] [12] [] t177061 = true := by
  decide +kernel
def t177060 : CertTree := (.advance 1 3 t197029)
theorem t177060_ok : checkTreeNode 12 85 13 [1,9,4,8,0,7,11,6,0,3,2] [] [] t177060 = true := by
  dsimp only [t177060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197029_ok]
  decide +kernel
def t177059 : CertTree := (.advance 0 3 t197028)
theorem t177059_ok : checkTreeNode 12 85 13 [1,8,4,0,11,7,10,6,0,3,2] [] [] t177059 = true := by
  dsimp only [t177059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197028_ok]
  decide +kernel
def t177058 : CertTree := (.advance 0 3 t197027)
theorem t177058_ok : checkTreeNode 12 85 13 [1,8,4,11,10,7,0,6,0,3,2] [] [] t177058 = true := by
  dsimp only [t177058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197027_ok]
  decide +kernel
def t177057 : CertTree := (.advance 0 3 t197026)
theorem t177057_ok : checkTreeNode 12 85 13 [1,8,4,10,0,7,11,6,0,3,2] [] [] t177057 = true := by
  dsimp only [t177057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197026_ok]
  decide +kernel
def t177056 : CertTree := (.conflictDup 6 8 8 11)
theorem t177056_ok : checkTreeNode 12 85 13 [1,9,4,0,7,8,11,6,12,3,2] [] [] t177056 = true := by
  decide +kernel
def t177055 : CertTree := (.conflictDup 1 4 5 8)
theorem t177055_ok : checkTreeNode 12 85 13 [1,9,4,12,7,8,11,6,0,3,2] [] [] t177055 = true := by
  decide +kernel
def t177054 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177054_ok : checkTreeNode 12 85 13 [1,9,4,0,7,8,11,6,0,3,2] [12] [] t177054 = true := by
  decide +kernel
def t177053 : CertTree := (.advance 0 3 t197025)
theorem t177053_ok : checkTreeNode 12 85 13 [1,8,4,0,7,11,10,6,0,3,2] [] [] t177053 = true := by
  dsimp only [t177053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197025_ok]
  decide +kernel
def t177052 : CertTree := (.advance 0 3 t197024)
theorem t177052_ok : checkTreeNode 12 85 13 [1,8,4,11,7,0,10,6,0,3,2] [] [] t177052 = true := by
  dsimp only [t177052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197024_ok]
  decide +kernel
def t177051 : CertTree := (.branch false t197020 [(3,t197021),(4,t197022),(8,t197023)])
theorem t177051_ok : checkTreeNode 12 85 13 [1,7,4,0,0,9,10,6,0,3,2] [] [] t177051 = true := by
  dsimp only [t177051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197020_ok,t197021_ok,t197022_ok,t197023_ok]
  decide +kernel
def t177050 : CertTree := (.branch false t197016 [(3,t197017),(6,t197018),(8,t197019)])
theorem t177050_ok : checkTreeNode 12 85 13 [1,7,4,0,10,9,0,6,0,3,2] [] [] t177050 = true := by
  dsimp only [t177050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197016_ok,t197017_ok,t197018_ok,t197019_ok]
  decide +kernel
def t177049 : CertTree := (.branch false t197012 [(3,t197013),(5,t197014),(8,t197015)])
theorem t177049_ok : checkTreeNode 12 85 13 [1,7,4,0,9,0,10,6,0,3,2] [] [] t177049 = true := by
  dsimp only [t177049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197012_ok,t197013_ok,t197014_ok,t197015_ok]
  decide +kernel
def t177048 : CertTree := (.branch false t197008 [(3,t197009),(6,t197010),(8,t197011)])
theorem t177048_ok : checkTreeNode 12 85 13 [1,7,4,0,9,10,0,6,0,3,2] [] [] t177048 = true := by
  dsimp only [t177048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197008_ok,t197009_ok,t197010_ok,t197011_ok]
  decide +kernel
def t144028 : CertTree := (.conflictDup 2 4 8 10)
theorem t144028_ok : checkTreeNode 12 85 12 [1,0,4,10,9,8,7,6,11,3,2] [] [] t144028 = true := by
  decide +kernel
def t144027 : CertTree := (.conflictDup 1 3 5 7)
theorem t144027_ok : checkTreeNode 12 85 12 [1,11,4,10,9,8,7,6,0,3,2] [] [] t144027 = true := by
  decide +kernel
def t144026 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t144026_ok : checkTreeNode 12 85 12 [1,0,4,10,9,8,7,6,0,3,2] [11] [] t144026 = true := by
  decide +kernel
def t144025 : CertTree := (.branch false t177065 [(3,t177066),(8,t177067)])
theorem t144025_ok : checkTreeNode 12 85 12 [1,10,4,0,8,9,7,6,0,3,2] [] [] t144025 = true := by
  dsimp only [t144025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177065_ok,t177066_ok,t177067_ok]
  decide +kernel
def t144024 : CertTree := (.advance 2 4 t177064)
theorem t144024_ok : checkTreeNode 12 85 12 [1,10,4,8,9,0,7,6,0,3,2] [] [] t144024 = true := by
  dsimp only [t144024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177064_ok]
  decide +kernel
def t144023 : CertTree := (.conflictDup 6 8 8 10)
theorem t144023_ok : checkTreeNode 12 85 12 [1,0,4,9,10,7,8,6,11,3,2] [] [] t144023 = true := by
  decide +kernel
def t144022 : CertTree := (.conflictDup 1 3 5 7)
theorem t144022_ok : checkTreeNode 12 85 12 [1,11,4,9,10,7,8,6,0,3,2] [] [] t144022 = true := by
  decide +kernel
def t144021 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t144021_ok : checkTreeNode 12 85 12 [1,0,4,9,10,7,8,6,0,3,2] [11] [] t144021 = true := by
  decide +kernel
def t144020 : CertTree := (.conflictDup 0 3 8 10)
theorem t144020_ok : checkTreeNode 12 85 12 [1,9,4,0,8,7,0,6,11,3,2] [] [] t144020 = true := by
  decide +kernel
def t144019 : CertTree := (.branch false t177061 [(3,t177062),(8,t177063)])
theorem t144019_ok : checkTreeNode 12 85 12 [1,9,4,0,8,7,11,6,0,3,2] [] [] t144019 = true := by
  dsimp only [t144019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177061_ok,t177062_ok,t177063_ok]
  decide +kernel
def t144018 : CertTree := (.conflictDup 2 4 4 6)
theorem t144018_ok : checkTreeNode 12 85 12 [1,9,4,11,8,7,0,6,0,3,2] [] [] t144018 = true := by
  decide +kernel
def t144017 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144017_ok : checkTreeNode 12 85 12 [1,9,4,0,8,7,0,6,0,3,2] [11] [] t144017 = true := by
  decide +kernel
def t144016 : CertTree := (.conflictDup 0 3 8 10)
theorem t144016_ok : checkTreeNode 12 85 12 [1,9,4,8,0,7,0,6,11,3,2] [] [] t144016 = true := by
  decide +kernel
def t144015 : CertTree := (.advance 2 4 t177060)
theorem t144015_ok : checkTreeNode 12 85 12 [1,9,4,8,0,7,11,6,0,3,2] [] [] t144015 = true := by
  dsimp only [t144015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177060_ok]
  decide +kernel
def t144014 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t144014_ok : checkTreeNode 12 85 12 [1,9,4,8,11,7,0,6,0,3,2] [] [] t144014 = true := by
  decide +kernel
def t144013 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144013_ok : checkTreeNode 12 85 12 [1,9,4,8,0,7,0,6,0,3,2] [11] [] t144013 = true := by
  decide +kernel
def t144012 : CertTree := (.conflictDup 6 8 8 11)
theorem t144012_ok : checkTreeNode 12 85 12 [1,8,4,0,0,7,10,6,11,3,2] [] [] t144012 = true := by
  decide +kernel
def t144011 : CertTree := (.advance 1 3 t177059)
theorem t144011_ok : checkTreeNode 12 85 12 [1,8,4,0,11,7,10,6,0,3,2] [] [] t144011 = true := by
  dsimp only [t144011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177059_ok]
  decide +kernel
def t144010 : CertTree := (.conflictDup 1 4 5 8)
theorem t144010_ok : checkTreeNode 12 85 12 [1,8,4,11,0,7,10,6,0,3,2] [] [] t144010 = true := by
  decide +kernel
def t144009 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t144009_ok : checkTreeNode 12 85 12 [1,8,4,0,0,7,10,6,0,3,2] [11] [] t144009 = true := by
  decide +kernel
def t144008 : CertTree := (.conflictDup 4 6 7 9)
theorem t144008_ok : checkTreeNode 12 85 12 [1,8,4,0,10,7,0,6,11,3,2] [] [] t144008 = true := by
  decide +kernel
def t144007 : CertTree := (.conflictDup 4 6 6 8)
theorem t144007_ok : checkTreeNode 12 85 12 [1,8,4,0,10,7,11,6,0,3,2] [] [] t144007 = true := by
  decide +kernel
def t144006 : CertTree := (.advance 1 3 t177058)
theorem t144006_ok : checkTreeNode 12 85 12 [1,8,4,11,10,7,0,6,0,3,2] [] [] t144006 = true := by
  dsimp only [t144006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177058_ok]
  decide +kernel
def t144005 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144005_ok : checkTreeNode 12 85 12 [1,8,4,0,10,7,0,6,0,3,2] [11] [] t144005 = true := by
  decide +kernel
def t144004 : CertTree := (.conflictDup 2 4 8 10)
theorem t144004_ok : checkTreeNode 12 85 12 [1,8,4,10,0,7,0,6,11,3,2] [] [] t144004 = true := by
  decide +kernel
def t144003 : CertTree := (.advance 1 3 t177057)
theorem t144003_ok : checkTreeNode 12 85 12 [1,8,4,10,0,7,11,6,0,3,2] [] [] t144003 = true := by
  dsimp only [t144003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177057_ok]
  decide +kernel
def t144002 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc),(3333,p 0x39ce)] [])
theorem t144002_ok : checkTreeNode 12 85 12 [1,8,4,10,11,7,0,6,0,3,2] [] [] t144002 = true := by
  decide +kernel
def t144001 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144001_ok : checkTreeNode 12 85 12 [1,8,4,10,0,7,0,6,0,3,2] [11] [] t144001 = true := by
  decide +kernel
def t144000 : CertTree := (.conflictDup 0 3 8 10)
theorem t144000_ok : checkTreeNode 12 85 12 [1,9,4,0,7,8,0,6,11,3,2] [] [] t144000 = true := by
  decide +kernel
def t143999 : CertTree := (.branch false t177054 [(3,t177055),(8,t177056)])
theorem t143999_ok : checkTreeNode 12 85 12 [1,9,4,0,7,8,11,6,0,3,2] [] [] t143999 = true := by
  dsimp only [t143999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177054_ok,t177055_ok,t177056_ok]
  decide +kernel
def t143998 : CertTree := (.conflictDup 2 4 4 6)
theorem t143998_ok : checkTreeNode 12 85 12 [1,9,4,11,7,8,0,6,0,3,2] [] [] t143998 = true := by
  decide +kernel
def t143997 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143997_ok : checkTreeNode 12 85 12 [1,9,4,0,7,8,0,6,0,3,2] [11] [] t143997 = true := by
  decide +kernel
def t143996 : CertTree := (.conflictDup 6 8 8 11)
theorem t143996_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,10,6,11,3,2] [] [] t143996 = true := by
  decide +kernel
def t143995 : CertTree := (.advance 1 3 t177053)
theorem t143995_ok : checkTreeNode 12 85 12 [1,8,4,0,7,11,10,6,0,3,2] [] [] t143995 = true := by
  dsimp only [t143995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177053_ok]
  decide +kernel
def t143994 : CertTree := (.advance 1 3 t177052)
theorem t143994_ok : checkTreeNode 12 85 12 [1,8,4,11,7,0,10,6,0,3,2] [] [] t143994 = true := by
  dsimp only [t143994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177052_ok]
  decide +kernel
def t143993 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143993_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,10,6,0,3,2] [11] [] t143993 = true := by
  decide +kernel
def t143992 : CertTree := (.conflictDup 4 6 7 9)
theorem t143992_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,0,6,11,3,2] [] [] t143992 = true := by
  decide +kernel
def t143991 : CertTree := (.conflictDup 4 6 6 8)
theorem t143991_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,11,6,0,3,2] [] [] t143991 = true := by
  decide +kernel
def t143990 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t143990_ok : checkTreeNode 12 85 12 [1,8,4,11,7,10,0,6,0,3,2] [] [] t143990 = true := by
  decide +kernel
def t143989 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143989_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,0,6,0,3,2] [11] [] t143989 = true := by
  decide +kernel
def t143988 : CertTree := (.advance 0 3 t177051)
theorem t143988_ok : checkTreeNode 12 85 12 [1,7,4,0,0,9,10,6,0,3,2] [] [] t143988 = true := by
  dsimp only [t143988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177051_ok]
  decide +kernel
def t143987 : CertTree := (.advance 0 3 t177050)
theorem t143987_ok : checkTreeNode 12 85 12 [1,7,4,0,10,9,0,6,0,3,2] [] [] t143987 = true := by
  dsimp only [t143987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177050_ok]
  decide +kernel
def t143986 : CertTree := (.advance 0 3 t177049)
theorem t143986_ok : checkTreeNode 12 85 12 [1,7,4,0,9,0,10,6,0,3,2] [] [] t143986 = true := by
  dsimp only [t143986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177049_ok]
  decide +kernel
def t143985 : CertTree := (.advance 0 3 t177048)
theorem t143985_ok : checkTreeNode 12 85 12 [1,7,4,0,9,10,0,6,0,3,2] [] [] t143985 = true := by
  dsimp only [t143985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177048_ok]
  decide +kernel
def t105103 : CertTree := (.conflictDup 5 7 8 11)
theorem t105103_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,7,6,10,3,2] [] [] t105103 = true := by
  decide +kernel
def t105102 : CertTree := (.branch false t144026 [(1,t144027),(8,t144028)])
theorem t105102_ok : checkTreeNode 12 85 11 [1,0,4,10,9,8,7,6,0,3,2] [] [] t105102 = true := by
  dsimp only [t105102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144026_ok,t144027_ok,t144028_ok]
  decide +kernel
def t105101 : CertTree := (.conflictDup 0 3 5 7)
theorem t105101_ok : checkTreeNode 12 85 11 [1,10,4,0,9,8,7,6,0,3,2] [] [] t105101 = true := by
  decide +kernel
def t105100 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105100_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,7,6,0,3,2] [10] [] t105100 = true := by
  decide +kernel
def t105099 : CertTree := (.conflictDup 6 8 8 10)
theorem t105099_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,7,6,10,3,2] [] [] t105099 = true := by
  decide +kernel
def t105098 : CertTree := (.conflictDup 2 5 5 8)
theorem t105098_ok : checkTreeNode 12 85 11 [1,0,4,10,8,9,7,6,0,3,2] [] [] t105098 = true := by
  decide +kernel
def t105097 : CertTree := (.advance 0 2 t144025)
theorem t105097_ok : checkTreeNode 12 85 11 [1,10,4,0,8,9,7,6,0,3,2] [] [] t105097 = true := by
  dsimp only [t105097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144025_ok]
  decide +kernel
def t105096 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105096_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,7,6,0,3,2] [10] [] t105096 = true := by
  decide +kernel
def t105095 : CertTree := (.conflictDup 6 8 8 10)
theorem t105095_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,7,6,10,3,2] [] [] t105095 = true := by
  decide +kernel
def t105094 : CertTree := (.conflictDup 2 5 5 8)
theorem t105094_ok : checkTreeNode 12 85 11 [1,0,4,8,10,9,7,6,0,3,2] [] [] t105094 = true := by
  decide +kernel
def t105093 : CertTree := (.conflictDup 1 4 5 8)
theorem t105093_ok : checkTreeNode 12 85 11 [1,10,4,8,0,9,7,6,0,3,2] [] [] t105093 = true := by
  decide +kernel
def t105092 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105092_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,7,6,0,3,2] [10] [] t105092 = true := by
  decide +kernel
def t105091 : CertTree := (.conflictDup 6 8 8 10)
theorem t105091_ok : checkTreeNode 12 85 11 [1,0,4,8,9,0,7,6,10,3,2] [] [] t105091 = true := by
  decide +kernel
def t105090 : CertTree := (.conflictDup 3 5 5 7)
theorem t105090_ok : checkTreeNode 12 85 11 [1,0,4,8,9,10,7,6,0,3,2] [] [] t105090 = true := by
  decide +kernel
def t105089 : CertTree := (.advance 0 2 t144024)
theorem t105089_ok : checkTreeNode 12 85 11 [1,10,4,8,9,0,7,6,0,3,2] [] [] t105089 = true := by
  dsimp only [t105089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144024_ok]
  decide +kernel
def t105088 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t105088_ok : checkTreeNode 12 85 11 [1,0,4,8,9,0,7,6,0,3,2] [10] [] t105088 = true := by
  decide +kernel
def t105087 : CertTree := (.conflictDup 5 7 8 11)
theorem t105087_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,8,6,10,3,2] [] [] t105087 = true := by
  decide +kernel
def t105086 : CertTree := (.conflictDup 2 4 6 8)
theorem t105086_ok : checkTreeNode 12 85 11 [1,0,4,10,9,7,8,6,0,3,2] [] [] t105086 = true := by
  decide +kernel
def t105085 : CertTree := (.conflictDup 1 3 6 8)
theorem t105085_ok : checkTreeNode 12 85 11 [1,10,4,0,9,7,8,6,0,3,2] [] [] t105085 = true := by
  decide +kernel
def t105084 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105084_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,8,6,0,3,2] [10] [] t105084 = true := by
  decide +kernel
def t105083 : CertTree := (.conflictDup 5 7 8 11)
theorem t105083_ok : checkTreeNode 12 85 11 [1,0,4,9,0,7,8,6,10,3,2] [] [] t105083 = true := by
  decide +kernel
def t105082 : CertTree := (.branch false t144021 [(1,t144022),(8,t144023)])
theorem t105082_ok : checkTreeNode 12 85 11 [1,0,4,9,10,7,8,6,0,3,2] [] [] t105082 = true := by
  dsimp only [t105082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144021_ok,t144022_ok,t144023_ok]
  decide +kernel
def t105081 : CertTree := (.conflictDup 1 3 6 8)
theorem t105081_ok : checkTreeNode 12 85 11 [1,10,4,9,0,7,8,6,0,3,2] [] [] t105081 = true := by
  decide +kernel
def t105080 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105080_ok : checkTreeNode 12 85 11 [1,0,4,9,0,7,8,6,0,3,2] [10] [] t105080 = true := by
  decide +kernel
def t105079 : CertTree := (.branch false t144017 [(3,t144018),(6,t144019),(8,t144020)])
theorem t105079_ok : checkTreeNode 12 85 11 [1,9,4,0,8,7,0,6,0,3,2] [] [] t105079 = true := by
  dsimp only [t105079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144017_ok,t144018_ok,t144019_ok,t144020_ok]
  decide +kernel
def t105078 : CertTree := (.conflictDup 6 8 8 11)
theorem t105078_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,9,6,10,3,2] [] [] t105078 = true := by
  decide +kernel
def t105077 : CertTree := (.conflictDup 2 5 5 8)
theorem t105077_ok : checkTreeNode 12 85 11 [1,0,4,8,10,7,9,6,0,3,2] [] [] t105077 = true := by
  decide +kernel
def t105076 : CertTree := (.conflictDup 0 3 6 8)
theorem t105076_ok : checkTreeNode 12 85 11 [1,10,4,8,0,7,9,6,0,3,2] [] [] t105076 = true := by
  decide +kernel
def t105075 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105075_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,9,6,0,3,2] [10] [] t105075 = true := by
  decide +kernel
def t105074 : CertTree := (.branch false t144013 [(4,t144014),(6,t144015),(8,t144016)])
theorem t105074_ok : checkTreeNode 12 85 11 [1,9,4,8,0,7,0,6,0,3,2] [] [] t105074 = true := by
  dsimp only [t105074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144013_ok,t144014_ok,t144015_ok,t144016_ok]
  decide +kernel
def t105073 : CertTree := (.conflictDup 0 3 8 10)
theorem t105073_ok : checkTreeNode 12 85 11 [1,8,4,0,0,7,0,6,10,3,2] [] [] t105073 = true := by
  decide +kernel
def t105072 : CertTree := (.branch false t144009 [(3,t144010),(4,t144011),(8,t144012)])
theorem t105072_ok : checkTreeNode 12 85 11 [1,8,4,0,0,7,10,6,0,3,2] [] [] t105072 = true := by
  dsimp only [t105072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144009_ok,t144010_ok,t144011_ok,t144012_ok]
  decide +kernel
def t105071 : CertTree := (.branch false t144005 [(3,t144006),(6,t144007),(8,t144008)])
theorem t105071_ok : checkTreeNode 12 85 11 [1,8,4,0,10,7,0,6,0,3,2] [] [] t105071 = true := by
  dsimp only [t105071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144005_ok,t144006_ok,t144007_ok,t144008_ok]
  decide +kernel
def t105070 : CertTree := (.branch false t144001 [(4,t144002),(6,t144003),(8,t144004)])
theorem t105070_ok : checkTreeNode 12 85 11 [1,8,4,10,0,7,0,6,0,3,2] [] [] t105070 = true := by
  dsimp only [t105070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144001_ok,t144002_ok,t144003_ok,t144004_ok]
  decide +kernel
def t105069 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t105069_ok : checkTreeNode 12 85 11 [1,8,4,0,0,7,0,6,0,3,2] [10] [] t105069 = true := by
  decide +kernel
def t105068 : CertTree := (.conflictDup 4 6 7 9)
theorem t105068_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,8,6,10,3,2] [] [] t105068 = true := by
  decide +kernel
def t105067 : CertTree := (.conflictDup 2 4 6 8)
theorem t105067_ok : checkTreeNode 12 85 11 [1,0,4,10,7,9,8,6,0,3,2] [] [] t105067 = true := by
  decide +kernel
def t105066 : CertTree := (.conflictDup 1 3 6 8)
theorem t105066_ok : checkTreeNode 12 85 11 [1,10,4,0,7,9,8,6,0,3,2] [] [] t105066 = true := by
  decide +kernel
def t105065 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105065_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,8,6,0,3,2] [10] [] t105065 = true := by
  decide +kernel
def t105064 : CertTree := (.conflictDup 2 4 8 10)
theorem t105064_ok : checkTreeNode 12 85 11 [1,0,4,9,7,0,8,6,10,3,2] [] [] t105064 = true := by
  decide +kernel
def t105063 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t105063_ok : checkTreeNode 12 85 11 [1,0,4,9,7,10,8,6,0,3,2] [] [] t105063 = true := by
  decide +kernel
def t105062 : CertTree := (.conflictDup 1 3 6 8)
theorem t105062_ok : checkTreeNode 12 85 11 [1,10,4,9,7,0,8,6,0,3,2] [] [] t105062 = true := by
  decide +kernel
def t105061 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t105061_ok : checkTreeNode 12 85 11 [1,0,4,9,7,0,8,6,0,3,2] [10] [] t105061 = true := by
  decide +kernel
def t105060 : CertTree := (.branch false t143997 [(3,t143998),(6,t143999),(8,t144000)])
theorem t105060_ok : checkTreeNode 12 85 11 [1,9,4,0,7,8,0,6,0,3,2] [] [] t105060 = true := by
  dsimp only [t105060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143997_ok,t143998_ok,t143999_ok,t144000_ok]
  decide +kernel
def t105059 : CertTree := (.conflictDup 0 3 8 10)
theorem t105059_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,0,6,10,3,2] [] [] t105059 = true := by
  decide +kernel
def t105058 : CertTree := (.branch false t143993 [(3,t143994),(5,t143995),(8,t143996)])
theorem t105058_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,10,6,0,3,2] [] [] t105058 = true := by
  dsimp only [t105058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143993_ok,t143994_ok,t143995_ok,t143996_ok]
  decide +kernel
def t105057 : CertTree := (.branch false t143989 [(3,t143990),(6,t143991),(8,t143992)])
theorem t105057_ok : checkTreeNode 12 85 11 [1,8,4,0,7,10,0,6,0,3,2] [] [] t105057 = true := by
  dsimp only [t105057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143989_ok,t143990_ok,t143991_ok,t143992_ok]
  decide +kernel
def t105056 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t105056_ok : checkTreeNode 12 85 11 [1,8,4,10,7,0,0,6,0,3,2] [] [] t105056 = true := by
  decide +kernel
def t105055 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105055_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,0,6,0,3,2] [10] [] t105055 = true := by
  decide +kernel
def t105054 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105054_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,8,6,10,3,2] [] [] t105054 = true := by
  decide +kernel
def t105053 : CertTree := (.conflictDup 3 5 5 7)
theorem t105053_ok : checkTreeNode 12 85 11 [1,0,4,7,10,9,8,6,0,3,2] [] [] t105053 = true := by
  decide +kernel
def t105052 : CertTree := (.conflictDup 1 3 6 8)
theorem t105052_ok : checkTreeNode 12 85 11 [1,10,4,7,0,9,8,6,0,3,2] [] [] t105052 = true := by
  decide +kernel
def t105051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105051_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,8,6,0,3,2] [10] [] t105051 = true := by
  decide +kernel
def t105050 : CertTree := (.conflictDup 3 5 7 9)
theorem t105050_ok : checkTreeNode 12 85 11 [1,0,4,7,9,0,8,6,10,3,2] [] [] t105050 = true := by
  decide +kernel
def t105049 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t105049_ok : checkTreeNode 12 85 11 [1,0,4,7,9,10,8,6,0,3,2] [] [] t105049 = true := by
  decide +kernel
def t105048 : CertTree := (.conflictDup 1 3 6 8)
theorem t105048_ok : checkTreeNode 12 85 11 [1,10,4,7,9,0,8,6,0,3,2] [] [] t105048 = true := by
  decide +kernel
def t105047 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t105047_ok : checkTreeNode 12 85 11 [1,0,4,7,9,0,8,6,0,3,2] [10] [] t105047 = true := by
  decide +kernel
def t105046 : CertTree := (.conflictDup 6 8 8 11)
theorem t105046_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,9,6,10,3,2] [] [] t105046 = true := by
  decide +kernel
def t105045 : CertTree := (.conflictDup 3 5 5 7)
theorem t105045_ok : checkTreeNode 12 85 11 [1,0,4,7,10,8,9,6,0,3,2] [] [] t105045 = true := by
  decide +kernel
def t105044 : CertTree := (.conflictDup 0 3 6 8)
theorem t105044_ok : checkTreeNode 12 85 11 [1,10,4,7,0,8,9,6,0,3,2] [] [] t105044 = true := by
  decide +kernel
def t105043 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105043_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,9,6,0,3,2] [10] [] t105043 = true := by
  decide +kernel
def t105042 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t105042_ok : checkTreeNode 12 85 11 [1,7,4,0,0,9,0,6,10,3,2] [] [] t105042 = true := by
  decide +kernel
def t105041 : CertTree := (.advance 1 3 t143988)
theorem t105041_ok : checkTreeNode 12 85 11 [1,7,4,0,0,9,10,6,0,3,2] [] [] t105041 = true := by
  dsimp only [t105041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143988_ok]
  decide +kernel
def t105040 : CertTree := (.advance 1 3 t143987)
theorem t105040_ok : checkTreeNode 12 85 11 [1,7,4,0,10,9,0,6,0,3,2] [] [] t105040 = true := by
  dsimp only [t105040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143987_ok]
  decide +kernel
def t105039 : CertTree := (.dual 1 [(1,p 0x12948739c294a)] [])
theorem t105039_ok : checkTreeNode 12 85 11 [1,7,4,10,0,9,0,6,0,3,2] [] [] t105039 = true := by
  decide +kernel
def t105038 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t105038_ok : checkTreeNode 12 85 11 [1,7,4,0,0,9,0,6,0,3,2] [10] [] t105038 = true := by
  decide +kernel
def t105037 : CertTree := (.dual 2 [(1,p 0xf3463142908),(1,p 0x39ce)] [])
theorem t105037_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,0,6,10,3,2] [] [] t105037 = true := by
  decide +kernel
def t105036 : CertTree := (.advance 1 3 t143986)
theorem t105036_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,10,6,0,3,2] [] [] t105036 = true := by
  dsimp only [t105036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143986_ok]
  decide +kernel
def t105035 : CertTree := (.advance 1 3 t143985)
theorem t105035_ok : checkTreeNode 12 85 11 [1,7,4,0,9,10,0,6,0,3,2] [] [] t105035 = true := by
  dsimp only [t105035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143985_ok]
  decide +kernel
def t105034 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t105034_ok : checkTreeNode 12 85 11 [1,7,4,10,9,0,0,6,0,3,2] [] [] t105034 = true := by
  decide +kernel
def t105033 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105033_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,0,6,0,3,2] [10] [] t105033 = true := by
  decide +kernel
def t67337 : CertTree := (.conflictDup 5 7 7 9)
theorem t67337_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,7,6,9,3,2] [] [] t67337 = true := by
  decide +kernel
def t67336 : CertTree := (.branch false t105100 [(1,t105101),(3,t105102),(8,t105103)])
theorem t67336_ok : checkTreeNode 12 85 10 [1,0,4,0,9,8,7,6,0,3,2] [] [] t67336 = true := by
  dsimp only [t67336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105100_ok,t105101_ok,t105102_ok,t105103_ok]
  decide +kernel
def t67335 : CertTree := (.conflictDup 2 4 6 8)
theorem t67335_ok : checkTreeNode 12 85 10 [1,0,4,9,0,8,7,6,0,3,2] [] [] t67335 = true := by
  decide +kernel
def t67334 : CertTree := (.conflictDup 1 3 6 8)
theorem t67334_ok : checkTreeNode 12 85 10 [1,9,4,0,0,8,7,6,0,3,2] [] [] t67334 = true := by
  decide +kernel
def t67333 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t67333_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,7,6,0,3,2] [9] [] t67333 = true := by
  decide +kernel
def t67332 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67332_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,7,6,9,3,2] [] [] t67332 = true := by
  decide +kernel
def t67331 : CertTree := (.branch false t105096 [(1,t105097),(3,t105098),(8,t105099)])
theorem t67331_ok : checkTreeNode 12 85 10 [1,0,4,0,8,9,7,6,0,3,2] [] [] t67331 = true := by
  dsimp only [t67331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105096_ok,t105097_ok,t105098_ok,t105099_ok]
  decide +kernel
def t67330 : CertTree := (.conflictDup 2 4 6 8)
theorem t67330_ok : checkTreeNode 12 85 10 [1,0,4,9,8,0,7,6,0,3,2] [] [] t67330 = true := by
  decide +kernel
def t67329 : CertTree := (.conflictDup 1 3 6 8)
theorem t67329_ok : checkTreeNode 12 85 10 [1,9,4,0,8,0,7,6,0,3,2] [] [] t67329 = true := by
  decide +kernel
def t67328 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67328_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,7,6,0,3,2] [9] [] t67328 = true := by
  decide +kernel
def t67327 : CertTree := (.conflictDup 2 4 8 10)
theorem t67327_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,7,6,9,3,2] [] [] t67327 = true := by
  decide +kernel
def t67326 : CertTree := (.branch false t105092 [(1,t105093),(4,t105094),(8,t105095)])
theorem t67326_ok : checkTreeNode 12 85 10 [1,0,4,8,0,9,7,6,0,3,2] [] [] t67326 = true := by
  dsimp only [t67326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105092_ok,t105093_ok,t105094_ok,t105095_ok]
  decide +kernel
def t67325 : CertTree := (.branch false t105088 [(1,t105089),(5,t105090),(8,t105091)])
theorem t67325_ok : checkTreeNode 12 85 10 [1,0,4,8,9,0,7,6,0,3,2] [] [] t67325 = true := by
  dsimp only [t67325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105088_ok,t105089_ok,t105090_ok,t105091_ok]
  decide +kernel
def t67324 : CertTree := (.conflictDup 1 3 6 8)
theorem t67324_ok : checkTreeNode 12 85 10 [1,9,4,8,0,0,7,6,0,3,2] [] [] t67324 = true := by
  decide +kernel
def t67323 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67323_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,7,6,0,3,2] [9] [] t67323 = true := by
  decide +kernel
def t67322 : CertTree := (.conflictDup 6 8 8 11)
theorem t67322_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,8,6,9,3,2] [] [] t67322 = true := by
  decide +kernel
def t67321 : CertTree := (.branch false t105084 [(1,t105085),(3,t105086),(8,t105087)])
theorem t67321_ok : checkTreeNode 12 85 10 [1,0,4,0,9,7,8,6,0,3,2] [] [] t67321 = true := by
  dsimp only [t67321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105084_ok,t105085_ok,t105086_ok,t105087_ok]
  decide +kernel
def t67320 : CertTree := (.branch false t105080 [(1,t105081),(4,t105082),(8,t105083)])
theorem t67320_ok : checkTreeNode 12 85 10 [1,0,4,9,0,7,8,6,0,3,2] [] [] t67320 = true := by
  dsimp only [t67320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105080_ok,t105081_ok,t105082_ok,t105083_ok]
  decide +kernel
def t67319 : CertTree := (.conflictDup 0 3 6 8)
theorem t67319_ok : checkTreeNode 12 85 10 [1,9,4,0,0,7,8,6,0,3,2] [] [] t67319 = true := by
  decide +kernel
def t67318 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t67318_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,8,6,0,3,2] [9] [] t67318 = true := by
  decide +kernel
def t67317 : CertTree := (.conflictDup 4 6 7 9)
theorem t67317_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,0,6,9,3,2] [] [] t67317 = true := by
  decide +kernel
def t67316 : CertTree := (.conflictDup 4 6 6 8)
theorem t67316_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,9,6,0,3,2] [] [] t67316 = true := by
  decide +kernel
def t67315 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t67315_ok : checkTreeNode 12 85 10 [1,0,4,9,8,7,0,6,0,3,2] [] [] t67315 = true := by
  decide +kernel
def t67314 : CertTree := (.advance 0 2 t105079)
theorem t67314_ok : checkTreeNode 12 85 10 [1,9,4,0,8,7,0,6,0,3,2] [] [] t67314 = true := by
  dsimp only [t67314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105079_ok]
  decide +kernel
def t67313 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67313_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,0,6,0,3,2] [9] [] t67313 = true := by
  decide +kernel
def t67312 : CertTree := (.conflictDup 2 4 8 10)
theorem t67312_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,0,6,9,3,2] [] [] t67312 = true := by
  decide +kernel
def t67311 : CertTree := (.branch false t105075 [(1,t105076),(4,t105077),(8,t105078)])
theorem t67311_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,9,6,0,3,2] [] [] t67311 = true := by
  dsimp only [t67311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105075_ok,t105076_ok,t105077_ok,t105078_ok]
  decide +kernel
def t67310 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67310_ok : checkTreeNode 12 85 10 [1,0,4,8,9,7,0,6,0,3,2] [] [] t67310 = true := by
  decide +kernel
def t67309 : CertTree := (.advance 0 2 t105074)
theorem t67309_ok : checkTreeNode 12 85 10 [1,9,4,8,0,7,0,6,0,3,2] [] [] t67309 = true := by
  dsimp only [t67309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105074_ok]
  decide +kernel
def t67308 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67308_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,0,6,0,3,2] [9] [] t67308 = true := by
  decide +kernel
def t67307 : CertTree := (.branch false t105069 [(3,t105070),(4,t105071),(6,t105072),(8,t105073)])
theorem t67307_ok : checkTreeNode 12 85 10 [1,8,4,0,0,7,0,6,0,3,2] [] [] t67307 = true := by
  dsimp only [t67307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105069_ok,t105070_ok,t105071_ok,t105072_ok,t105073_ok]
  decide +kernel
def t67306 : CertTree := (.conflictDup 6 8 8 11)
theorem t67306_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,8,6,9,3,2] [] [] t67306 = true := by
  decide +kernel
def t67305 : CertTree := (.branch false t105065 [(1,t105066),(3,t105067),(8,t105068)])
theorem t67305_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,8,6,0,3,2] [] [] t67305 = true := by
  dsimp only [t67305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105065_ok,t105066_ok,t105067_ok,t105068_ok]
  decide +kernel
def t67304 : CertTree := (.branch false t105061 [(1,t105062),(5,t105063),(8,t105064)])
theorem t67304_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,8,6,0,3,2] [] [] t67304 = true := by
  dsimp only [t67304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105061_ok,t105062_ok,t105063_ok,t105064_ok]
  decide +kernel
def t67303 : CertTree := (.conflictDup 0 3 6 8)
theorem t67303_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,8,6,0,3,2] [] [] t67303 = true := by
  decide +kernel
def t67302 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67302_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,8,6,0,3,2] [9] [] t67302 = true := by
  decide +kernel
def t67301 : CertTree := (.conflictDup 4 6 7 9)
theorem t67301_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,0,6,9,3,2] [] [] t67301 = true := by
  decide +kernel
def t67300 : CertTree := (.conflictDup 4 6 6 8)
theorem t67300_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,9,6,0,3,2] [] [] t67300 = true := by
  decide +kernel
def t67299 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67299_ok : checkTreeNode 12 85 10 [1,0,4,9,7,8,0,6,0,3,2] [] [] t67299 = true := by
  decide +kernel
def t67298 : CertTree := (.advance 0 2 t105060)
theorem t67298_ok : checkTreeNode 12 85 10 [1,9,4,0,7,8,0,6,0,3,2] [] [] t67298 = true := by
  dsimp only [t67298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105060_ok]
  decide +kernel
def t67297 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67297_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,0,6,0,3,2] [9] [] t67297 = true := by
  decide +kernel
def t67296 : CertTree := (.branch false t105055 [(3,t105056),(5,t105057),(6,t105058),(8,t105059)])
theorem t67296_ok : checkTreeNode 12 85 10 [1,8,4,0,7,0,0,6,0,3,2] [] [] t67296 = true := by
  dsimp only [t67296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105055_ok,t105056_ok,t105057_ok,t105058_ok,t105059_ok]
  decide +kernel
def t67295 : CertTree := (.conflictDup 6 8 8 11)
theorem t67295_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,8,6,9,3,2] [] [] t67295 = true := by
  decide +kernel
def t67294 : CertTree := (.branch false t105051 [(1,t105052),(4,t105053),(8,t105054)])
theorem t67294_ok : checkTreeNode 12 85 10 [1,0,4,7,0,9,8,6,0,3,2] [] [] t67294 = true := by
  dsimp only [t67294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105051_ok,t105052_ok,t105053_ok,t105054_ok]
  decide +kernel
def t67293 : CertTree := (.branch false t105047 [(1,t105048),(5,t105049),(8,t105050)])
theorem t67293_ok : checkTreeNode 12 85 10 [1,0,4,7,9,0,8,6,0,3,2] [] [] t67293 = true := by
  dsimp only [t67293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105047_ok,t105048_ok,t105049_ok,t105050_ok]
  decide +kernel
def t67292 : CertTree := (.conflictDup 0 3 6 8)
theorem t67292_ok : checkTreeNode 12 85 10 [1,9,4,7,0,0,8,6,0,3,2] [] [] t67292 = true := by
  decide +kernel
def t67291 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67291_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,8,6,0,3,2] [9] [] t67291 = true := by
  decide +kernel
def t67290 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67290_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,0,6,9,3,2] [] [] t67290 = true := by
  decide +kernel
def t67289 : CertTree := (.branch false t105043 [(1,t105044),(4,t105045),(8,t105046)])
theorem t67289_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,9,6,0,3,2] [] [] t67289 = true := by
  dsimp only [t67289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105043_ok,t105044_ok,t105045_ok,t105046_ok]
  decide +kernel
def t67288 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67288_ok : checkTreeNode 12 85 10 [1,0,4,7,9,8,0,6,0,3,2] [] [] t67288 = true := by
  decide +kernel
def t67287 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t67287_ok : checkTreeNode 12 85 10 [1,9,4,7,0,8,0,6,0,3,2] [] [] t67287 = true := by
  decide +kernel
def t67286 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67286_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,0,6,0,3,2] [9] [] t67286 = true := by
  decide +kernel
def t67285 : CertTree := (.conflictDup 0 3 8 10)
theorem t67285_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,0,6,9,3,2] [] [] t67285 = true := by
  decide +kernel
def t67284 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t67284_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,9,6,0,3,2] [] [] t67284 = true := by
  decide +kernel
def t67283 : CertTree := (.branch false t105038 [(3,t105039),(4,t105040),(6,t105041),(8,t105042)])
theorem t67283_ok : checkTreeNode 12 85 10 [1,7,4,0,0,9,0,6,0,3,2] [] [] t67283 = true := by
  dsimp only [t67283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105038_ok,t105039_ok,t105040_ok,t105041_ok,t105042_ok]
  decide +kernel
def t67282 : CertTree := (.branch false t105033 [(3,t105034),(5,t105035),(6,t105036),(8,t105037)])
theorem t67282_ok : checkTreeNode 12 85 10 [1,7,4,0,9,0,0,6,0,3,2] [] [] t67282 = true := by
  dsimp only [t67282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105033_ok,t105034_ok,t105035_ok,t105036_ok,t105037_ok]
  decide +kernel
def t67281 : CertTree := (.dual 9999 [(769,p 0x2e5a504d13452902946),(769,p 0x2e5a5044f3452902946),(3847,p 0x79a294a)] [])
theorem t67281_ok : checkTreeNode 12 85 10 [1,7,4,9,0,0,0,6,0,3,2] [] [] t67281 = true := by
  decide +kernel
def t67280 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t67280_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,0,6,0,3,2] [9] [] t67280 = true := by
  decide +kernel
def t36226 : CertTree := (.conflictDup 6 8 8 11)
theorem t36226_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,7,6,8,3,2] [] [] t36226 = true := by
  decide +kernel
def t36225 : CertTree := (.branch false t67333 [(1,t67334),(3,t67335),(4,t67336),(8,t67337)])
theorem t36225_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,7,6,0,3,2] [] [] t36225 = true := by
  dsimp only [t36225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67333_ok,t67334_ok,t67335_ok,t67336_ok,t67337_ok]
  decide +kernel
def t36224 : CertTree := (.branch false t67328 [(1,t67329),(3,t67330),(5,t67331),(8,t67332)])
theorem t36224_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,7,6,0,3,2] [] [] t36224 = true := by
  dsimp only [t36224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67328_ok,t67329_ok,t67330_ok,t67331_ok,t67332_ok]
  decide +kernel
def t36223 : CertTree := (.branch false t67323 [(1,t67324),(4,t67325),(5,t67326),(8,t67327)])
theorem t36223_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,7,6,0,3,2] [] [] t36223 = true := by
  dsimp only [t36223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67323_ok,t67324_ok,t67325_ok,t67326_ok,t67327_ok]
  decide +kernel
def t36222 : CertTree := (.conflictDup 0 3 6 8)
theorem t36222_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,7,6,0,3,2] [] [] t36222 = true := by
  decide +kernel
def t36221 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36221_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,7,6,0,3,2] [8] [] t36221 = true := by
  decide +kernel
def t36220 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36220_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,0,6,8,3,2] [] [] t36220 = true := by
  decide +kernel
def t36219 : CertTree := (.branch false t67318 [(1,t67319),(3,t67320),(4,t67321),(8,t67322)])
theorem t36219_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,8,6,0,3,2] [] [] t36219 = true := by
  dsimp only [t36219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67318_ok,t67319_ok,t67320_ok,t67321_ok,t67322_ok]
  decide +kernel
def t36218 : CertTree := (.branch false t67313 [(1,t67314),(3,t67315),(6,t67316),(8,t67317)])
theorem t36218_ok : checkTreeNode 12 85 9 [1,0,4,0,8,7,0,6,0,3,2] [] [] t36218 = true := by
  dsimp only [t36218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67313_ok,t67314_ok,t67315_ok,t67316_ok,t67317_ok]
  decide +kernel
def t36217 : CertTree := (.branch false t67308 [(1,t67309),(4,t67310),(6,t67311),(8,t67312)])
theorem t36217_ok : checkTreeNode 12 85 9 [1,0,4,8,0,7,0,6,0,3,2] [] [] t36217 = true := by
  dsimp only [t36217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67308_ok,t67309_ok,t67310_ok,t67311_ok,t67312_ok]
  decide +kernel
def t36216 : CertTree := (.advance 0 2 t67307)
theorem t36216_ok : checkTreeNode 12 85 9 [1,8,4,0,0,7,0,6,0,3,2] [] [] t36216 = true := by
  dsimp only [t36216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67307_ok]
  decide +kernel
def t36215 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t36215_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,0,6,0,3,2] [8] [] t36215 = true := by
  decide +kernel
def t36214 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36214_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,0,6,8,3,2] [] [] t36214 = true := by
  decide +kernel
def t36213 : CertTree := (.branch false t67302 [(1,t67303),(3,t67304),(5,t67305),(8,t67306)])
theorem t36213_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,8,6,0,3,2] [] [] t36213 = true := by
  dsimp only [t36213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67302_ok,t67303_ok,t67304_ok,t67305_ok,t67306_ok]
  decide +kernel
def t36212 : CertTree := (.branch false t67297 [(1,t67298),(3,t67299),(6,t67300),(8,t67301)])
theorem t36212_ok : checkTreeNode 12 85 9 [1,0,4,0,7,8,0,6,0,3,2] [] [] t36212 = true := by
  dsimp only [t36212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67297_ok,t67298_ok,t67299_ok,t67300_ok,t67301_ok]
  decide +kernel
def t36211 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t36211_ok : checkTreeNode 12 85 9 [1,0,4,8,7,0,0,6,0,3,2] [] [] t36211 = true := by
  decide +kernel
def t36210 : CertTree := (.advance 0 2 t67296)
theorem t36210_ok : checkTreeNode 12 85 9 [1,8,4,0,7,0,0,6,0,3,2] [] [] t36210 = true := by
  dsimp only [t36210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67296_ok]
  decide +kernel
def t36209 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36209_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,0,6,0,3,2] [8] [] t36209 = true := by
  decide +kernel
def t36208 : CertTree := (.conflictDup 2 4 8 10)
theorem t36208_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,0,6,8,3,2] [] [] t36208 = true := by
  decide +kernel
def t36207 : CertTree := (.branch false t67291 [(1,t67292),(4,t67293),(5,t67294),(8,t67295)])
theorem t36207_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,8,6,0,3,2] [] [] t36207 = true := by
  dsimp only [t36207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67291_ok,t67292_ok,t67293_ok,t67294_ok,t67295_ok]
  decide +kernel
def t36206 : CertTree := (.branch false t67286 [(1,t67287),(4,t67288),(6,t67289),(8,t67290)])
theorem t36206_ok : checkTreeNode 12 85 9 [1,0,4,7,0,8,0,6,0,3,2] [] [] t36206 = true := by
  dsimp only [t36206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67286_ok,t67287_ok,t67288_ok,t67289_ok,t67290_ok]
  decide +kernel
def t36205 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t36205_ok : checkTreeNode 12 85 9 [1,0,4,7,8,0,0,6,0,3,2] [] [] t36205 = true := by
  decide +kernel
def t36204 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513452902946),(3333,p 0x79a294a)] [])
theorem t36204_ok : checkTreeNode 12 85 9 [1,8,4,7,0,0,0,6,0,3,2] [] [] t36204 = true := by
  decide +kernel
def t36203 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36203_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,0,6,0,3,2] [8] [] t36203 = true := by
  decide +kernel
def t36202 : CertTree := (.branch false t67280 [(3,t67281),(4,t67282),(5,t67283),(6,t67284),(8,t67285)])
theorem t36202_ok : checkTreeNode 12 85 9 [1,7,4,0,0,0,0,6,0,3,2] [] [] t36202 = true := by
  dsimp only [t36202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67280_ok,t67281_ok,t67282_ok,t67283_ok,t67284_ok,t67285_ok]
  decide +kernel
def t18400 : CertTree := (.dual 10000 [(111,p 0x5d744d1883122082),(1111,p 0x4d13cd1483122082),(667,p 0x113cd14840e1882),(111,p 0x1a294a)] [])
theorem t18400_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,6,7,3,2] [] [] t18400 = true := by
  decide +kernel
def t18399 : CertTree := (.branch false t36221 [(1,t36222),(3,t36223),(4,t36224),(5,t36225),(8,t36226)])
theorem t18399_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,7,6,0,3,2] [] [] t18399 = true := by
  dsimp only [t18399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36221_ok,t36222_ok,t36223_ok,t36224_ok,t36225_ok,t36226_ok]
  decide +kernel
def t18398 : CertTree := (.branch false t36215 [(1,t36216),(3,t36217),(4,t36218),(6,t36219),(8,t36220)])
theorem t18398_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,0,6,0,3,2] [] [] t18398 = true := by
  dsimp only [t18398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36215_ok,t36216_ok,t36217_ok,t36218_ok,t36219_ok,t36220_ok]
  decide +kernel
def t18397 : CertTree := (.branch false t36209 [(1,t36210),(3,t36211),(5,t36212),(6,t36213),(8,t36214)])
theorem t18397_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,0,6,0,3,2] [] [] t18397 = true := by
  dsimp only [t18397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36209_ok,t36210_ok,t36211_ok,t36212_ok,t36213_ok,t36214_ok]
  decide +kernel
def t18396 : CertTree := (.branch false t36203 [(1,t36204),(4,t36205),(5,t36206),(6,t36207),(8,t36208)])
theorem t18396_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,0,6,0,3,2] [] [] t18396 = true := by
  dsimp only [t18396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36203_ok,t36204_ok,t36205_ok,t36206_ok,t36207_ok,t36208_ok]
  decide +kernel
def t18395 : CertTree := (.advance 0 2 t36202)
theorem t18395_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,0,6,0,3,2] [] [] t18395 = true := by
  dsimp only [t18395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36202_ok]
  decide +kernel
def t18394 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t18394_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,0,6,0,3,2] [7] [] t18394 = true := by
  decide +kernel
def t8610 : CertTree := (.branch false t18394 [(1,t18395),(3,t18396),(4,t18397),(5,t18398),(6,t18399),(8,t18400)])
theorem t8610_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,6,0,3,2] [] [] t8610 = true := by
  dsimp only [t8610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18394_ok,t18395_ok,t18396_ok,t18397_ok,t18398_ok,t18399_ok,t18400_ok]
  decide +kernel
end Pure12L85
