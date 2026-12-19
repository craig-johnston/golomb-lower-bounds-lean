import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211003 : CertTree := (.conflictDup 1 5 6 10)
theorem t211003_ok : checkTreeNode 12 85 18 [1,3,10,17,6,9,12,8,11,5,2] [] [] t211003 = true := by
  decide +kernel
def t211002 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211002_ok : checkTreeNode 12 85 18 [1,3,10,0,6,9,12,8,11,5,2] [17] [] t211002 = true := by
  decide +kernel
def t210488 : CertTree := (.branch false t211002 [(3,t211003)])
theorem t210488_ok : checkTreeNode 12 85 17 [1,3,10,0,6,9,12,8,11,5,2] [] [] t210488 = true := by
  dsimp only [t210488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211002_ok,t211003_ok]
  decide +kernel
def t209063 : CertTree := (.advance 8 10 t210488)
theorem t209063_ok : checkTreeNode 12 85 16 [1,3,10,0,6,9,12,8,11,5,2] [] [] t209063 = true := by
  dsimp only [t209063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210488_ok]
  decide +kernel
def t204617 : CertTree := (.advance 4 6 t209063)
theorem t204617_ok : checkTreeNode 12 85 15 [1,3,10,0,6,9,12,8,11,5,2] [] [] t204617 = true := by
  dsimp only [t204617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209063_ok]
  decide +kernel
def t204616 : CertTree := (.conflictDup 5 7 8 11)
theorem t204616_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,10,8,14,5,2] [] [] t204616 = true := by
  decide +kernel
def t204615 : CertTree := (.conflictDup 2 5 5 8)
theorem t204615_ok : checkTreeNode 12 85 15 [1,3,9,14,6,11,10,8,0,5,2] [] [] t204615 = true := by
  decide +kernel
def t204614 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204614_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,10,8,0,5,2] [14] [] t204614 = true := by
  decide +kernel
def t204613 : CertTree := (.conflictDup 1 5 7 11)
theorem t204613_ok : checkTreeNode 12 85 15 [1,3,9,11,6,0,10,8,14,5,2] [] [] t204613 = true := by
  decide +kernel
def t204612 : CertTree := (.conflictDup 0 4 5 7)
theorem t204612_ok : checkTreeNode 12 85 15 [1,3,9,11,6,14,10,8,0,5,2] [] [] t204612 = true := by
  decide +kernel
def t204611 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204611_ok : checkTreeNode 12 85 15 [1,3,9,11,6,0,10,8,0,5,2] [14] [] t204611 = true := by
  decide +kernel
def t204610 : CertTree := (.conflictDup 5 7 8 11)
theorem t204610_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,11,8,14,5,2] [] [] t204610 = true := by
  decide +kernel
def t204609 : CertTree := (.conflictDup 2 5 5 8)
theorem t204609_ok : checkTreeNode 12 85 15 [1,3,9,14,6,10,11,8,0,5,2] [] [] t204609 = true := by
  decide +kernel
def t204608 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204608_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,11,8,0,5,2] [14] [] t204608 = true := by
  decide +kernel
def t204607 : CertTree := (.conflictDup 1 5 7 11)
theorem t204607_ok : checkTreeNode 12 85 15 [1,3,9,11,6,10,0,8,14,5,2] [] [] t204607 = true := by
  decide +kernel
def t204606 : CertTree := (.conflictDup 0 4 5 7)
theorem t204606_ok : checkTreeNode 12 85 15 [1,3,9,11,6,10,14,8,0,5,2] [] [] t204606 = true := by
  decide +kernel
def t204605 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204605_ok : checkTreeNode 12 85 15 [1,3,9,11,6,10,0,8,0,5,2] [14] [] t204605 = true := by
  decide +kernel
def t204604 : CertTree := (.conflictDup 5 7 8 10)
theorem t204604_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,8,10,14,5,2] [] [] t204604 = true := by
  decide +kernel
def t204603 : CertTree := (.conflictDup 2 5 5 8)
theorem t204603_ok : checkTreeNode 12 85 15 [1,3,9,14,6,11,8,10,0,5,2] [] [] t204603 = true := by
  decide +kernel
def t204602 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204602_ok : checkTreeNode 12 85 15 [1,3,9,0,6,11,8,10,0,5,2] [14] [] t204602 = true := by
  decide +kernel
def t204601 : CertTree := (.conflictDup 1 5 7 10)
theorem t204601_ok : checkTreeNode 12 85 15 [1,3,9,11,6,0,8,10,14,5,2] [] [] t204601 = true := by
  decide +kernel
def t204600 : CertTree := (.conflictDup 2 4 4 6)
theorem t204600_ok : checkTreeNode 12 85 15 [1,3,9,11,6,14,8,10,0,5,2] [] [] t204600 = true := by
  decide +kernel
def t204599 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204599_ok : checkTreeNode 12 85 15 [1,3,9,11,6,0,8,10,0,5,2] [14] [] t204599 = true := by
  decide +kernel
def t204598 : CertTree := (.conflictDup 6 8 8 10)
theorem t204598_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,8,11,14,5,2] [] [] t204598 = true := by
  decide +kernel
def t204597 : CertTree := (.conflictDup 2 5 5 8)
theorem t204597_ok : checkTreeNode 12 85 15 [1,3,9,14,6,10,8,11,0,5,2] [] [] t204597 = true := by
  decide +kernel
def t204596 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204596_ok : checkTreeNode 12 85 15 [1,3,9,0,6,10,8,11,0,5,2] [14] [] t204596 = true := by
  decide +kernel
def t193550 : CertTree := (.advance 0 3 t204617)
theorem t193550_ok : checkTreeNode 12 85 14 [1,3,10,0,6,9,12,8,11,5,2] [] [] t193550 = true := by
  dsimp only [t193550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204617_ok]
  decide +kernel
def t193549 : CertTree := (.branch false t204614 [(3,t204615),(8,t204616)])
theorem t193549_ok : checkTreeNode 12 85 14 [1,3,9,0,6,11,10,8,0,5,2] [] [] t193549 = true := by
  dsimp only [t193549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204614_ok,t204615_ok,t204616_ok]
  decide +kernel
def t193548 : CertTree := (.branch false t204611 [(5,t204612),(8,t204613)])
theorem t193548_ok : checkTreeNode 12 85 14 [1,3,9,11,6,0,10,8,0,5,2] [] [] t193548 = true := by
  dsimp only [t193548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204611_ok,t204612_ok,t204613_ok]
  decide +kernel
def t193547 : CertTree := (.branch false t204608 [(3,t204609),(8,t204610)])
theorem t193547_ok : checkTreeNode 12 85 14 [1,3,9,0,6,10,11,8,0,5,2] [] [] t193547 = true := by
  dsimp only [t193547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204608_ok,t204609_ok,t204610_ok]
  decide +kernel
def t193546 : CertTree := (.branch false t204605 [(6,t204606),(8,t204607)])
theorem t193546_ok : checkTreeNode 12 85 14 [1,3,9,11,6,10,0,8,0,5,2] [] [] t193546 = true := by
  dsimp only [t193546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204605_ok,t204606_ok,t204607_ok]
  decide +kernel
def t193545 : CertTree := (.conflictDup 5 7 8 11)
theorem t193545_ok : checkTreeNode 12 85 14 [1,3,11,10,6,12,8,9,13,5,2] [] [] t193545 = true := by
  decide +kernel
def t193544 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t193544_ok : checkTreeNode 12 85 14 [1,3,11,10,6,12,8,9,0,5,2] [13] [] t193544 = true := by
  decide +kernel
def t193543 : CertTree := (.branch false t204602 [(3,t204603),(8,t204604)])
theorem t193543_ok : checkTreeNode 12 85 14 [1,3,9,0,6,11,8,10,0,5,2] [] [] t193543 = true := by
  dsimp only [t193543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204602_ok,t204603_ok,t204604_ok]
  decide +kernel
def t193542 : CertTree := (.branch false t204599 [(5,t204600),(8,t204601)])
theorem t193542_ok : checkTreeNode 12 85 14 [1,3,9,11,6,0,8,10,0,5,2] [] [] t193542 = true := by
  dsimp only [t193542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204599_ok,t204600_ok,t204601_ok]
  decide +kernel
def t193541 : CertTree := (.branch false t204596 [(3,t204597),(8,t204598)])
theorem t193541_ok : checkTreeNode 12 85 14 [1,3,9,0,6,10,8,11,0,5,2] [] [] t193541 = true := by
  dsimp only [t193541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204596_ok,t204597_ok,t204598_ok]
  decide +kernel
def t170952 : CertTree := (.conflictDup 5 7 8 11)
theorem t170952_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,9,8,12,5,2] [] [] t170952 = true := by
  decide +kernel
def t170951 : CertTree := (.conflictDup 0 4 5 8)
theorem t170951_ok : checkTreeNode 12 85 13 [1,3,11,12,6,10,9,8,0,5,2] [] [] t170951 = true := by
  decide +kernel
def t170950 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t170950_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,9,8,0,5,2] [12] [] t170950 = true := by
  decide +kernel
def t170949 : CertTree := (.conflictDup 6 8 8 10)
theorem t170949_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,9,8,12,5,2] [] [] t170949 = true := by
  decide +kernel
def t170948 : CertTree := (.conflictDup 2 4 5 7)
theorem t170948_ok : checkTreeNode 12 85 13 [1,3,11,10,6,12,9,8,0,5,2] [] [] t170948 = true := by
  decide +kernel
def t170947 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t170947_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,9,8,0,5,2] [12] [] t170947 = true := by
  decide +kernel
def t170946 : CertTree := (.conflictDup 4 6 8 11)
theorem t170946_ok : checkTreeNode 12 85 13 [1,3,10,0,6,12,9,8,11,5,2] [] [] t170946 = true := by
  decide +kernel
def t170945 : CertTree := (.conflictDup 3 5 8 11)
theorem t170945_ok : checkTreeNode 12 85 13 [1,3,10,12,6,0,9,8,11,5,2] [] [] t170945 = true := by
  decide +kernel
def t170944 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t170944_ok : checkTreeNode 12 85 13 [1,3,10,0,6,0,9,8,11,5,2] [12] [] t170944 = true := by
  decide +kernel
def t170943 : CertTree := (.conflictDup 5 7 8 11)
theorem t170943_ok : checkTreeNode 12 85 13 [1,3,0,11,6,9,10,8,12,5,2] [] [] t170943 = true := by
  decide +kernel
def t170942 : CertTree := (.conflictDup 0 4 5 8)
theorem t170942_ok : checkTreeNode 12 85 13 [1,3,12,11,6,9,10,8,0,5,2] [] [] t170942 = true := by
  decide +kernel
def t170941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170941_ok : checkTreeNode 12 85 13 [1,3,0,11,6,9,10,8,0,5,2] [12] [] t170941 = true := by
  decide +kernel
def t170940 : CertTree := (.conflictDup 6 8 8 11)
theorem t170940_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,11,8,12,5,2] [] [] t170940 = true := by
  decide +kernel
def t170939 : CertTree := (.conflictDup 2 5 5 8)
theorem t170939_ok : checkTreeNode 12 85 13 [1,3,12,10,6,9,11,8,0,5,2] [] [] t170939 = true := by
  decide +kernel
def t170938 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170938_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,11,8,0,5,2] [12] [] t170938 = true := by
  decide +kernel
def t170937 : CertTree := (.advance 1 3 t193550)
theorem t170937_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,12,8,11,5,2] [] [] t170937 = true := by
  dsimp only [t170937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193550_ok]
  decide +kernel
def t170936 : CertTree := (.conflictDup 3 5 8 11)
theorem t170936_ok : checkTreeNode 12 85 13 [1,3,10,12,6,9,0,8,11,5,2] [] [] t170936 = true := by
  decide +kernel
def t170935 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t170935_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,0,8,11,5,2] [12] [] t170935 = true := by
  decide +kernel
def t170934 : CertTree := (.conflictDup 6 8 8 11)
theorem t170934_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,11,8,12,5,2] [] [] t170934 = true := by
  decide +kernel
def t170933 : CertTree := (.conflictDup 2 5 5 8)
theorem t170933_ok : checkTreeNode 12 85 13 [1,3,10,12,6,9,11,8,0,5,2] [] [] t170933 = true := by
  decide +kernel
def t170932 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t170932_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,11,8,0,5,2] [12] [] t170932 = true := by
  decide +kernel
def t170931 : CertTree := (.conflictDup 3 5 8 10)
theorem t170931_ok : checkTreeNode 12 85 13 [1,3,10,11,6,9,0,8,12,5,2] [] [] t170931 = true := by
  decide +kernel
def t170930 : CertTree := (.conflictDup 2 4 5 7)
theorem t170930_ok : checkTreeNode 12 85 13 [1,3,10,11,6,9,12,8,0,5,2] [] [] t170930 = true := by
  decide +kernel
def t170929 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170929_ok : checkTreeNode 12 85 13 [1,3,10,11,6,9,0,8,0,5,2] [12] [] t170929 = true := by
  decide +kernel
def t170928 : CertTree := (.conflictDup 4 6 8 10)
theorem t170928_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,10,8,12,5,2] [] [] t170928 = true := by
  decide +kernel
def t170927 : CertTree := (.conflictDup 2 4 5 7)
theorem t170927_ok : checkTreeNode 12 85 13 [1,3,12,9,6,11,10,8,0,5,2] [] [] t170927 = true := by
  decide +kernel
def t170926 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170926_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,10,8,0,5,2] [12] [] t170926 = true := by
  decide +kernel
def t170925 : CertTree := (.conflictDup 6 8 8 11)
theorem t170925_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,11,8,12,5,2] [] [] t170925 = true := by
  decide +kernel
def t170924 : CertTree := (.conflictDup 2 4 5 7)
theorem t170924_ok : checkTreeNode 12 85 13 [1,3,12,9,6,10,11,8,0,5,2] [] [] t170924 = true := by
  decide +kernel
def t170923 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170923_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,11,8,0,5,2] [12] [] t170923 = true := by
  decide +kernel
def t170922 : CertTree := (.conflictDup 2 4 8 11)
theorem t170922_ok : checkTreeNode 12 85 13 [1,3,10,9,6,11,0,8,12,5,2] [] [] t170922 = true := by
  decide +kernel
def t170921 : CertTree := (.conflictDup 0 4 5 7)
theorem t170921_ok : checkTreeNode 12 85 13 [1,3,10,9,6,11,12,8,0,5,2] [] [] t170921 = true := by
  decide +kernel
def t170920 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170920_ok : checkTreeNode 12 85 13 [1,3,10,9,6,11,0,8,0,5,2] [12] [] t170920 = true := by
  decide +kernel
def t170919 : CertTree := (.advance 0 3 t193549)
theorem t170919_ok : checkTreeNode 12 85 13 [1,3,9,0,6,11,10,8,0,5,2] [] [] t170919 = true := by
  dsimp only [t170919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193549_ok]
  decide +kernel
def t170918 : CertTree := (.advance 0 3 t193548)
theorem t170918_ok : checkTreeNode 12 85 13 [1,3,9,11,6,0,10,8,0,5,2] [] [] t170918 = true := by
  dsimp only [t170918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193548_ok]
  decide +kernel
def t170917 : CertTree := (.advance 0 3 t193547)
theorem t170917_ok : checkTreeNode 12 85 13 [1,3,9,0,6,10,11,8,0,5,2] [] [] t170917 = true := by
  dsimp only [t170917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193547_ok]
  decide +kernel
def t170916 : CertTree := (.advance 0 3 t193546)
theorem t170916_ok : checkTreeNode 12 85 13 [1,3,9,11,6,10,0,8,0,5,2] [] [] t170916 = true := by
  dsimp only [t170916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193546_ok]
  decide +kernel
def t170915 : CertTree := (.conflictDup 4 7 7 11)
theorem t170915_ok : checkTreeNode 12 85 13 [1,3,0,11,6,12,8,10,9,5,2] [] [] t170915 = true := by
  decide +kernel
def t170914 : CertTree := (.conflictDup 0 3 8 11)
theorem t170914_ok : checkTreeNode 12 85 13 [1,3,12,11,6,0,8,10,9,5,2] [] [] t170914 = true := by
  decide +kernel
def t170913 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170913_ok : checkTreeNode 12 85 13 [1,3,0,11,6,0,8,10,9,5,2] [12] [] t170913 = true := by
  decide +kernel
def t170912 : CertTree := (.conflictDup 6 8 8 10)
theorem t170912_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,9,12,5,2] [] [] t170912 = true := by
  decide +kernel
def t170911 : CertTree := (.conflictDup 0 4 5 8)
theorem t170911_ok : checkTreeNode 12 85 13 [1,3,11,12,6,10,8,9,0,5,2] [] [] t170911 = true := by
  decide +kernel
def t170910 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t170910_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,9,0,5,2] [12] [] t170910 = true := by
  decide +kernel
def t170909 : CertTree := (.conflictDup 6 8 8 10)
theorem t170909_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,8,9,12,5,2] [] [] t170909 = true := by
  decide +kernel
def t170908 : CertTree := (.branch false t193544 [(8,t193545)])
theorem t170908_ok : checkTreeNode 12 85 13 [1,3,11,10,6,12,8,9,0,5,2] [] [] t170908 = true := by
  dsimp only [t170908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193544_ok,t193545_ok]
  decide +kernel
def t170907 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t170907_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,8,9,0,5,2] [12] [] t170907 = true := by
  decide +kernel
def t170906 : CertTree := (.conflictDup 4 6 8 11)
theorem t170906_ok : checkTreeNode 12 85 13 [1,3,10,0,6,12,8,9,11,5,2] [] [] t170906 = true := by
  decide +kernel
def t170905 : CertTree := (.conflictDup 3 5 8 11)
theorem t170905_ok : checkTreeNode 12 85 13 [1,3,10,12,6,0,8,9,11,5,2] [] [] t170905 = true := by
  decide +kernel
def t170904 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t170904_ok : checkTreeNode 12 85 13 [1,3,10,0,6,0,8,9,11,5,2] [12] [] t170904 = true := by
  decide +kernel
def t170903 : CertTree := (.conflictDup 6 8 8 11)
theorem t170903_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,8,11,12,5,2] [] [] t170903 = true := by
  decide +kernel
def t170902 : CertTree := (.conflictDup 2 5 5 8)
theorem t170902_ok : checkTreeNode 12 85 13 [1,3,12,10,6,9,8,11,0,5,2] [] [] t170902 = true := by
  decide +kernel
def t170901 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170901_ok : checkTreeNode 12 85 13 [1,3,0,10,6,9,8,11,0,5,2] [12] [] t170901 = true := by
  decide +kernel
def t170900 : CertTree := (.conflictDup 6 8 8 11)
theorem t170900_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,8,11,12,5,2] [] [] t170900 = true := by
  decide +kernel
def t170899 : CertTree := (.conflictDup 2 5 5 8)
theorem t170899_ok : checkTreeNode 12 85 13 [1,3,10,12,6,9,8,11,0,5,2] [] [] t170899 = true := by
  decide +kernel
def t170898 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t170898_ok : checkTreeNode 12 85 13 [1,3,10,0,6,9,8,11,0,5,2] [12] [] t170898 = true := by
  decide +kernel
def t170897 : CertTree := (.conflictDup 5 7 8 11)
theorem t170897_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,8,10,12,5,2] [] [] t170897 = true := by
  decide +kernel
def t170896 : CertTree := (.conflictDup 0 4 4 7)
theorem t170896_ok : checkTreeNode 12 85 13 [1,3,12,9,6,11,8,10,0,5,2] [] [] t170896 = true := by
  decide +kernel
def t170895 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170895_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,8,10,0,5,2] [12] [] t170895 = true := by
  decide +kernel
def t170894 : CertTree := (.conflictDup 6 8 8 11)
theorem t170894_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,8,11,12,5,2] [] [] t170894 = true := by
  decide +kernel
def t170893 : CertTree := (.conflictDup 1 4 4 7)
theorem t170893_ok : checkTreeNode 12 85 13 [1,3,12,9,6,10,8,11,0,5,2] [] [] t170893 = true := by
  decide +kernel
def t170892 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170892_ok : checkTreeNode 12 85 13 [1,3,0,9,6,10,8,11,0,5,2] [12] [] t170892 = true := by
  decide +kernel
def t170891 : CertTree := (.conflictDup 1 5 7 10)
theorem t170891_ok : checkTreeNode 12 85 13 [1,3,10,9,6,0,8,12,11,5,2] [] [] t170891 = true := by
  decide +kernel
def t170890 : CertTree := (.conflictDup 4 6 8 11)
theorem t170890_ok : checkTreeNode 12 85 13 [1,3,10,9,6,12,8,0,11,5,2] [] [] t170890 = true := by
  decide +kernel
def t170889 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t170889_ok : checkTreeNode 12 85 13 [1,3,10,9,6,0,8,0,11,5,2] [12] [] t170889 = true := by
  decide +kernel
def t170888 : CertTree := (.advance 0 3 t193543)
theorem t170888_ok : checkTreeNode 12 85 13 [1,3,9,0,6,11,8,10,0,5,2] [] [] t170888 = true := by
  dsimp only [t170888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193543_ok]
  decide +kernel
def t170887 : CertTree := (.advance 0 3 t193542)
theorem t170887_ok : checkTreeNode 12 85 13 [1,3,9,11,6,0,8,10,0,5,2] [] [] t170887 = true := by
  dsimp only [t170887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193542_ok]
  decide +kernel
def t170886 : CertTree := (.advance 0 3 t193541)
theorem t170886_ok : checkTreeNode 12 85 13 [1,3,9,0,6,10,8,11,0,5,2] [] [] t170886 = true := by
  dsimp only [t170886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193541_ok]
  decide +kernel
def t170885 : CertTree := (.conflictDup 6 8 8 11)
theorem t170885_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,9,12,5,2] [] [] t170885 = true := by
  decide +kernel
def t170884 : CertTree := (.conflictDup 0 4 5 8)
theorem t170884_ok : checkTreeNode 12 85 13 [1,3,12,11,6,8,10,9,0,5,2] [] [] t170884 = true := by
  decide +kernel
def t170883 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170883_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,9,0,5,2] [12] [] t170883 = true := by
  decide +kernel
def t170882 : CertTree := (.conflictDup 5 7 8 11)
theorem t170882_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,11,9,12,5,2] [] [] t170882 = true := by
  decide +kernel
def t170881 : CertTree := (.conflictDup 2 5 5 8)
theorem t170881_ok : checkTreeNode 12 85 13 [1,3,12,10,6,8,11,9,0,5,2] [] [] t170881 = true := by
  decide +kernel
def t170880 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170880_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,11,9,0,5,2] [12] [] t170880 = true := by
  decide +kernel
def t170879 : CertTree := (.conflictDup 3 5 8 11)
theorem t170879_ok : checkTreeNode 12 85 13 [1,3,0,12,6,8,9,10,11,5,2] [] [] t170879 = true := by
  decide +kernel
def t170878 : CertTree := (.conflictDup 0 3 8 10)
theorem t170878_ok : checkTreeNode 12 85 13 [1,3,12,0,6,8,9,10,11,5,2] [] [] t170878 = true := by
  decide +kernel
def t170877 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170877_ok : checkTreeNode 12 85 13 [1,3,0,0,6,8,9,10,11,5,2] [12] [] t170877 = true := by
  decide +kernel
def t170876 : CertTree := (.conflictDup 5 7 8 10)
theorem t170876_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,9,11,12,5,2] [] [] t170876 = true := by
  decide +kernel
def t170875 : CertTree := (.conflictDup 2 5 5 8)
theorem t170875_ok : checkTreeNode 12 85 13 [1,3,12,10,6,8,9,11,0,5,2] [] [] t170875 = true := by
  decide +kernel
def t170874 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170874_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,9,11,0,5,2] [12] [] t170874 = true := by
  decide +kernel
def t170873 : CertTree := (.conflictDup 4 7 7 10)
theorem t170873_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,12,10,11,5,2] [] [] t170873 = true := by
  decide +kernel
def t170872 : CertTree := (.conflictDup 0 3 8 10)
theorem t170872_ok : checkTreeNode 12 85 13 [1,3,12,9,6,8,0,10,11,5,2] [] [] t170872 = true := by
  decide +kernel
def t170871 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170871_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,0,10,11,5,2] [12] [] t170871 = true := by
  decide +kernel
def t170870 : CertTree := (.conflictDup 5 7 8 11)
theorem t170870_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,11,10,12,5,2] [] [] t170870 = true := by
  decide +kernel
def t170869 : CertTree := (.conflictDup 2 4 6 8)
theorem t170869_ok : checkTreeNode 12 85 13 [1,3,12,9,6,8,11,10,0,5,2] [] [] t170869 = true := by
  decide +kernel
def t170868 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170868_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,11,10,0,5,2] [12] [] t170868 = true := by
  decide +kernel
def t170867 : CertTree := (.conflictDup 3 6 7 9)
theorem t170867_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,10,11,12,5,2] [] [] t170867 = true := by
  decide +kernel
def t170866 : CertTree := (.conflictDup 2 4 6 8)
theorem t170866_ok : checkTreeNode 12 85 13 [1,3,12,9,6,8,10,11,0,5,2] [] [] t170866 = true := by
  decide +kernel
def t170865 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170865_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,10,11,0,5,2] [12] [] t170865 = true := by
  decide +kernel
def t135952 : CertTree := (.conflictDup 4 6 7 9)
theorem t135952_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,10,8,9,5,2] [] [] t135952 = true := by
  decide +kernel
def t135951 : CertTree := (.conflictDup 3 5 7 9)
theorem t135951_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,10,8,9,5,2] [] [] t135951 = true := by
  decide +kernel
def t135950 : CertTree := (.conflictDup 1 3 8 10)
theorem t135950_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,10,8,9,5,2] [] [] t135950 = true := by
  decide +kernel
def t135949 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135949_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,10,8,9,5,2] [11] [] t135949 = true := by
  decide +kernel
def t135948 : CertTree := (.conflictDup 4 6 8 10)
theorem t135948_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,9,8,11,5,2] [] [] t135948 = true := by
  decide +kernel
def t135947 : CertTree := (.conflictDup 3 5 6 8)
theorem t135947_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,9,8,0,5,2] [] [] t135947 = true := by
  decide +kernel
def t135946 : CertTree := (.branch false t170950 [(3,t170951),(8,t170952)])
theorem t135946_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,9,8,0,5,2] [] [] t135946 = true := by
  dsimp only [t135946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170950_ok,t170951_ok,t170952_ok]
  decide +kernel
def t135945 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135945_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,9,8,0,5,2] [11] [] t135945 = true := by
  decide +kernel
def t135944 : CertTree := (.conflictDup 3 5 8 10)
theorem t135944_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,9,8,11,5,2] [] [] t135944 = true := by
  decide +kernel
def t135943 : CertTree := (.conflictDup 4 6 6 8)
theorem t135943_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,9,8,0,5,2] [] [] t135943 = true := by
  decide +kernel
def t135942 : CertTree := (.branch false t170947 [(5,t170948),(8,t170949)])
theorem t135942_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,9,8,0,5,2] [] [] t135942 = true := by
  dsimp only [t135942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170947_ok,t170948_ok,t170949_ok]
  decide +kernel
def t135941 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135941_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,9,8,0,5,2] [11] [] t135941 = true := by
  decide +kernel
def t135940 : CertTree := (.branch false t170944 [(3,t170945),(5,t170946)])
theorem t135940_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,9,8,11,5,2] [] [] t135940 = true := by
  dsimp only [t135940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170944_ok,t170945_ok,t170946_ok]
  decide +kernel
def t135939 : CertTree := (.conflictDup 4 6 6 8)
theorem t135939_ok : checkTreeNode 12 85 12 [1,3,10,0,6,11,9,8,0,5,2] [] [] t135939 = true := by
  decide +kernel
def t135938 : CertTree := (.conflictDup 3 5 6 8)
theorem t135938_ok : checkTreeNode 12 85 12 [1,3,10,11,6,0,9,8,0,5,2] [] [] t135938 = true := by
  decide +kernel
def t135937 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t135937_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,9,8,0,5,2] [11] [] t135937 = true := by
  decide +kernel
def t135936 : CertTree := (.conflictDup 6 8 8 11)
theorem t135936_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,10,8,11,5,2] [] [] t135936 = true := by
  decide +kernel
def t135935 : CertTree := (.branch false t170941 [(2,t170942),(8,t170943)])
theorem t135935_ok : checkTreeNode 12 85 12 [1,3,0,11,6,9,10,8,0,5,2] [] [] t135935 = true := by
  dsimp only [t135935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170941_ok,t170942_ok,t170943_ok]
  decide +kernel
def t135934 : CertTree := (.conflictDup 0 3 4 6)
theorem t135934_ok : checkTreeNode 12 85 12 [1,3,11,0,6,9,10,8,0,5,2] [] [] t135934 = true := by
  decide +kernel
def t135933 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135933_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,10,8,0,5,2] [11] [] t135933 = true := by
  decide +kernel
def t135932 : CertTree := (.conflictDup 3 5 8 10)
theorem t135932_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,0,8,11,5,2] [] [] t135932 = true := by
  decide +kernel
def t135931 : CertTree := (.branch false t170938 [(2,t170939),(8,t170940)])
theorem t135931_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,11,8,0,5,2] [] [] t135931 = true := by
  dsimp only [t135931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170938_ok,t170939_ok,t170940_ok]
  decide +kernel
def t135930 : CertTree := (.conflictDup 0 3 4 6)
theorem t135930_ok : checkTreeNode 12 85 12 [1,3,11,10,6,9,0,8,0,5,2] [] [] t135930 = true := by
  decide +kernel
def t135929 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135929_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,0,8,0,5,2] [11] [] t135929 = true := by
  decide +kernel
def t135928 : CertTree := (.branch false t170935 [(3,t170936),(6,t170937)])
theorem t135928_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,0,8,11,5,2] [] [] t135928 = true := by
  dsimp only [t135928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170935_ok,t170936_ok,t170937_ok]
  decide +kernel
def t135927 : CertTree := (.branch false t170932 [(3,t170933),(8,t170934)])
theorem t135927_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,11,8,0,5,2] [] [] t135927 = true := by
  dsimp only [t135927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170932_ok,t170933_ok,t170934_ok]
  decide +kernel
def t135926 : CertTree := (.branch false t170929 [(6,t170930),(8,t170931)])
theorem t135926_ok : checkTreeNode 12 85 12 [1,3,10,11,6,9,0,8,0,5,2] [] [] t135926 = true := by
  dsimp only [t135926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170929_ok,t170930_ok,t170931_ok]
  decide +kernel
def t135925 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t135925_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,0,8,0,5,2] [11] [] t135925 = true := by
  decide +kernel
def t135924 : CertTree := (.conflictDup 6 8 8 11)
theorem t135924_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,10,8,11,5,2] [] [] t135924 = true := by
  decide +kernel
def t135923 : CertTree := (.branch false t170926 [(2,t170927),(8,t170928)])
theorem t135923_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,10,8,0,5,2] [] [] t135923 = true := by
  dsimp only [t135923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170926_ok,t170927_ok,t170928_ok]
  decide +kernel
def t135922 : CertTree := (.conflictDup 0 3 3 5)
theorem t135922_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,10,8,0,5,2] [] [] t135922 = true := by
  decide +kernel
def t135921 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135921_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,10,8,0,5,2] [11] [] t135921 = true := by
  decide +kernel
def t135920 : CertTree := (.conflictDup 4 6 8 10)
theorem t135920_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,0,8,11,5,2] [] [] t135920 = true := by
  decide +kernel
def t135919 : CertTree := (.branch false t170923 [(2,t170924),(8,t170925)])
theorem t135919_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,11,8,0,5,2] [] [] t135919 = true := by
  dsimp only [t135919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170923_ok,t170924_ok,t170925_ok]
  decide +kernel
def t135918 : CertTree := (.conflictDup 0 3 3 5)
theorem t135918_ok : checkTreeNode 12 85 12 [1,3,11,9,6,10,0,8,0,5,2] [] [] t135918 = true := by
  decide +kernel
def t135917 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135917_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,0,8,0,5,2] [11] [] t135917 = true := by
  decide +kernel
def t135916 : CertTree := (.conflictDup 2 4 7 9)
theorem t135916_ok : checkTreeNode 12 85 12 [1,3,10,9,6,0,0,8,11,5,2] [] [] t135916 = true := by
  decide +kernel
def t135915 : CertTree := (.conflictDup 2 4 6 8)
theorem t135915_ok : checkTreeNode 12 85 12 [1,3,10,9,6,0,11,8,0,5,2] [] [] t135915 = true := by
  decide +kernel
def t135914 : CertTree := (.branch false t170920 [(6,t170921),(8,t170922)])
theorem t135914_ok : checkTreeNode 12 85 12 [1,3,10,9,6,11,0,8,0,5,2] [] [] t135914 = true := by
  dsimp only [t135914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170920_ok,t170921_ok,t170922_ok]
  decide +kernel
def t135913 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t135913_ok : checkTreeNode 12 85 12 [1,3,10,9,6,0,0,8,0,5,2] [11] [] t135913 = true := by
  decide +kernel
def t135912 : CertTree := (.conflictDup 6 8 8 11)
theorem t135912_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,10,8,11,5,2] [] [] t135912 = true := by
  decide +kernel
def t135911 : CertTree := (.advance 1 3 t170919)
theorem t135911_ok : checkTreeNode 12 85 12 [1,3,9,0,6,11,10,8,0,5,2] [] [] t135911 = true := by
  dsimp only [t135911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170919_ok]
  decide +kernel
def t135910 : CertTree := (.advance 1 3 t170918)
theorem t135910_ok : checkTreeNode 12 85 12 [1,3,9,11,6,0,10,8,0,5,2] [] [] t135910 = true := by
  dsimp only [t135910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170918_ok]
  decide +kernel
def t135909 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t135909_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,10,8,0,5,2] [11] [] t135909 = true := by
  decide +kernel
def t135908 : CertTree := (.conflictDup 4 6 8 10)
theorem t135908_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,0,8,11,5,2] [] [] t135908 = true := by
  decide +kernel
def t135907 : CertTree := (.advance 1 3 t170917)
theorem t135907_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,11,8,0,5,2] [] [] t135907 = true := by
  dsimp only [t135907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170917_ok]
  decide +kernel
def t135906 : CertTree := (.advance 1 3 t170916)
theorem t135906_ok : checkTreeNode 12 85 12 [1,3,9,11,6,10,0,8,0,5,2] [] [] t135906 = true := by
  dsimp only [t135906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170916_ok]
  decide +kernel
def t135905 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t135905_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,0,8,0,5,2] [11] [] t135905 = true := by
  decide +kernel
def t135904 : CertTree := (.conflictDup 3 5 8 10)
theorem t135904_ok : checkTreeNode 12 85 12 [1,3,9,10,6,0,0,8,11,5,2] [] [] t135904 = true := by
  decide +kernel
def t135903 : CertTree := (.conflictDup 2 4 6 8)
theorem t135903_ok : checkTreeNode 12 85 12 [1,3,9,10,6,0,11,8,0,5,2] [] [] t135903 = true := by
  decide +kernel
def t135902 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t135902_ok : checkTreeNode 12 85 12 [1,3,9,10,6,11,0,8,0,5,2] [] [] t135902 = true := by
  decide +kernel
def t135901 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t135901_ok : checkTreeNode 12 85 12 [1,3,9,10,6,0,0,8,0,5,2] [11] [] t135901 = true := by
  decide +kernel
def t135900 : CertTree := (.conflictDup 5 7 7 9)
theorem t135900_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,8,10,9,5,2] [] [] t135900 = true := by
  decide +kernel
def t135899 : CertTree := (.branch false t170913 [(2,t170914),(5,t170915)])
theorem t135899_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,8,10,9,5,2] [] [] t135899 = true := by
  dsimp only [t135899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170913_ok,t170914_ok,t170915_ok]
  decide +kernel
def t135898 : CertTree := (.conflictDup 1 3 8 10)
theorem t135898_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,8,10,9,5,2] [] [] t135898 = true := by
  decide +kernel
def t135897 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135897_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,8,10,9,5,2] [11] [] t135897 = true := by
  decide +kernel
def t135896 : CertTree := (.conflictDup 5 7 8 11)
theorem t135896_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,9,11,5,2] [] [] t135896 = true := by
  decide +kernel
def t135895 : CertTree := (.conflictDup 3 5 6 8)
theorem t135895_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,8,9,0,5,2] [] [] t135895 = true := by
  decide +kernel
def t135894 : CertTree := (.branch false t170910 [(3,t170911),(8,t170912)])
theorem t135894_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,8,9,0,5,2] [] [] t135894 = true := by
  dsimp only [t135894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170910_ok,t170911_ok,t170912_ok]
  decide +kernel
def t135893 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135893_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,9,0,5,2] [11] [] t135893 = true := by
  decide +kernel
def t135892 : CertTree := (.conflictDup 3 5 8 10)
theorem t135892_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,9,11,5,2] [] [] t135892 = true := by
  decide +kernel
def t135891 : CertTree := (.conflictDup 4 6 6 8)
theorem t135891_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,8,9,0,5,2] [] [] t135891 = true := by
  decide +kernel
def t135890 : CertTree := (.branch false t170907 [(5,t170908),(8,t170909)])
theorem t135890_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,8,9,0,5,2] [] [] t135890 = true := by
  dsimp only [t135890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170907_ok,t170908_ok,t170909_ok]
  decide +kernel
def t135889 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135889_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,9,0,5,2] [11] [] t135889 = true := by
  decide +kernel
def t135888 : CertTree := (.branch false t170904 [(3,t170905),(5,t170906)])
theorem t135888_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,8,9,11,5,2] [] [] t135888 = true := by
  dsimp only [t135888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170904_ok,t170905_ok,t170906_ok]
  decide +kernel
def t135887 : CertTree := (.conflictDup 4 6 6 8)
theorem t135887_ok : checkTreeNode 12 85 12 [1,3,10,0,6,11,8,9,0,5,2] [] [] t135887 = true := by
  decide +kernel
def t135886 : CertTree := (.conflictDup 3 5 6 8)
theorem t135886_ok : checkTreeNode 12 85 12 [1,3,10,11,6,0,8,9,0,5,2] [] [] t135886 = true := by
  decide +kernel
def t135885 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t135885_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,8,9,0,5,2] [11] [] t135885 = true := by
  decide +kernel
def t135884 : CertTree := (.conflictDup 6 8 8 11)
theorem t135884_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,8,10,11,5,2] [] [] t135884 = true := by
  decide +kernel
def t135883 : CertTree := (.conflictDup 3 5 5 7)
theorem t135883_ok : checkTreeNode 12 85 12 [1,3,0,11,6,9,8,10,0,5,2] [] [] t135883 = true := by
  decide +kernel
def t135882 : CertTree := (.conflictDup 0 3 4 6)
theorem t135882_ok : checkTreeNode 12 85 12 [1,3,11,0,6,9,8,10,0,5,2] [] [] t135882 = true := by
  decide +kernel
def t135881 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135881_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,8,10,0,5,2] [11] [] t135881 = true := by
  decide +kernel
def t135880 : CertTree := (.conflictDup 3 5 8 10)
theorem t135880_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,8,0,11,5,2] [] [] t135880 = true := by
  decide +kernel
def t135879 : CertTree := (.branch false t170901 [(2,t170902),(8,t170903)])
theorem t135879_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,8,11,0,5,2] [] [] t135879 = true := by
  dsimp only [t135879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170901_ok,t170902_ok,t170903_ok]
  decide +kernel
def t135878 : CertTree := (.conflictDup 0 3 4 6)
theorem t135878_ok : checkTreeNode 12 85 12 [1,3,11,10,6,9,8,0,0,5,2] [] [] t135878 = true := by
  decide +kernel
def t135877 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135877_ok : checkTreeNode 12 85 12 [1,3,0,10,6,9,8,0,0,5,2] [11] [] t135877 = true := by
  decide +kernel
def t135876 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t135876_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,8,0,11,5,2] [] [] t135876 = true := by
  decide +kernel
def t135875 : CertTree := (.branch false t170898 [(3,t170899),(8,t170900)])
theorem t135875_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,8,11,0,5,2] [] [] t135875 = true := by
  dsimp only [t135875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170898_ok,t170899_ok,t170900_ok]
  decide +kernel
def t135874 : CertTree := (.conflictDup 3 5 5 7)
theorem t135874_ok : checkTreeNode 12 85 12 [1,3,10,11,6,9,8,0,0,5,2] [] [] t135874 = true := by
  decide +kernel
def t135873 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t135873_ok : checkTreeNode 12 85 12 [1,3,10,0,6,9,8,0,0,5,2] [11] [] t135873 = true := by
  decide +kernel
def t135872 : CertTree := (.conflictDup 6 8 8 11)
theorem t135872_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,8,10,11,5,2] [] [] t135872 = true := by
  decide +kernel
def t135871 : CertTree := (.branch false t170895 [(2,t170896),(8,t170897)])
theorem t135871_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,8,10,0,5,2] [] [] t135871 = true := by
  dsimp only [t135871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170895_ok,t170896_ok,t170897_ok]
  decide +kernel
def t135870 : CertTree := (.conflictDup 0 3 3 5)
theorem t135870_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,8,10,0,5,2] [] [] t135870 = true := by
  decide +kernel
def t135869 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135869_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,8,10,0,5,2] [11] [] t135869 = true := by
  decide +kernel
def t135868 : CertTree := (.conflictDup 5 7 8 11)
theorem t135868_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,8,0,11,5,2] [] [] t135868 = true := by
  decide +kernel
def t135867 : CertTree := (.branch false t170892 [(2,t170893),(8,t170894)])
theorem t135867_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,8,11,0,5,2] [] [] t135867 = true := by
  dsimp only [t135867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170892_ok,t170893_ok,t170894_ok]
  decide +kernel
def t135866 : CertTree := (.conflictDup 0 4 4 7)
theorem t135866_ok : checkTreeNode 12 85 12 [1,3,11,9,6,10,8,0,0,5,2] [] [] t135866 = true := by
  decide +kernel
def t135865 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135865_ok : checkTreeNode 12 85 12 [1,3,0,9,6,10,8,0,0,5,2] [11] [] t135865 = true := by
  decide +kernel
def t135864 : CertTree := (.branch false t170889 [(5,t170890),(7,t170891)])
theorem t135864_ok : checkTreeNode 12 85 12 [1,3,10,9,6,0,8,0,11,5,2] [] [] t135864 = true := by
  dsimp only [t135864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170889_ok,t170890_ok,t170891_ok]
  decide +kernel
def t135863 : CertTree := (.conflictDup 2 4 6 8)
theorem t135863_ok : checkTreeNode 12 85 12 [1,3,10,9,6,0,8,11,0,5,2] [] [] t135863 = true := by
  decide +kernel
def t135862 : CertTree := (.conflictDup 2 4 5 7)
theorem t135862_ok : checkTreeNode 12 85 12 [1,3,10,9,6,11,8,0,0,5,2] [] [] t135862 = true := by
  decide +kernel
def t135861 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t135861_ok : checkTreeNode 12 85 12 [1,3,10,9,6,0,8,0,0,5,2] [11] [] t135861 = true := by
  decide +kernel
def t135860 : CertTree := (.conflictDup 6 8 8 11)
theorem t135860_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,8,10,11,5,2] [] [] t135860 = true := by
  decide +kernel
def t135859 : CertTree := (.advance 1 3 t170888)
theorem t135859_ok : checkTreeNode 12 85 12 [1,3,9,0,6,11,8,10,0,5,2] [] [] t135859 = true := by
  dsimp only [t135859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170888_ok]
  decide +kernel
def t135858 : CertTree := (.advance 1 3 t170887)
theorem t135858_ok : checkTreeNode 12 85 12 [1,3,9,11,6,0,8,10,0,5,2] [] [] t135858 = true := by
  dsimp only [t135858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170887_ok]
  decide +kernel
def t135857 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t135857_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,8,10,0,5,2] [11] [] t135857 = true := by
  decide +kernel
def t135856 : CertTree := (.conflictDup 5 7 8 11)
theorem t135856_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,8,0,11,5,2] [] [] t135856 = true := by
  decide +kernel
def t135855 : CertTree := (.advance 1 3 t170886)
theorem t135855_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,8,11,0,5,2] [] [] t135855 = true := by
  dsimp only [t135855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170886_ok]
  decide +kernel
def t135854 : CertTree := (.conflictDup 0 4 4 7)
theorem t135854_ok : checkTreeNode 12 85 12 [1,3,9,11,6,10,8,0,0,5,2] [] [] t135854 = true := by
  decide +kernel
def t135853 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t135853_ok : checkTreeNode 12 85 12 [1,3,9,0,6,10,8,0,0,5,2] [11] [] t135853 = true := by
  decide +kernel
def t135852 : CertTree := (.conflictDup 3 5 8 10)
theorem t135852_ok : checkTreeNode 12 85 12 [1,3,9,10,6,0,8,0,11,5,2] [] [] t135852 = true := by
  decide +kernel
def t135851 : CertTree := (.conflictDup 2 4 6 8)
theorem t135851_ok : checkTreeNode 12 85 12 [1,3,9,10,6,0,8,11,0,5,2] [] [] t135851 = true := by
  decide +kernel
def t135850 : CertTree := (.conflictDup 2 4 5 7)
theorem t135850_ok : checkTreeNode 12 85 12 [1,3,9,10,6,11,8,0,0,5,2] [] [] t135850 = true := by
  decide +kernel
def t135849 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t135849_ok : checkTreeNode 12 85 12 [1,3,9,10,6,0,8,0,0,5,2] [11] [] t135849 = true := by
  decide +kernel
def t135848 : CertTree := (.conflictDup 5 7 7 9)
theorem t135848_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,11,9,10,5,2] [] [] t135848 = true := by
  decide +kernel
def t135847 : CertTree := (.conflictDup 3 5 8 11)
theorem t135847_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,0,9,10,5,2] [] [] t135847 = true := by
  decide +kernel
def t135846 : CertTree := (.conflictDup 0 3 8 10)
theorem t135846_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,0,9,10,5,2] [] [] t135846 = true := by
  decide +kernel
def t135845 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135845_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,0,9,10,5,2] [11] [] t135845 = true := by
  decide +kernel
def t135844 : CertTree := (.conflictDup 5 7 8 11)
theorem t135844_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,9,11,5,2] [] [] t135844 = true := by
  decide +kernel
def t135843 : CertTree := (.branch false t170883 [(2,t170884),(8,t170885)])
theorem t135843_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,10,9,0,5,2] [] [] t135843 = true := by
  dsimp only [t135843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170883_ok,t170884_ok,t170885_ok]
  decide +kernel
def t135842 : CertTree := (.conflictDup 1 3 4 6)
theorem t135842_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,10,9,0,5,2] [] [] t135842 = true := by
  decide +kernel
def t135841 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135841_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,9,0,5,2] [11] [] t135841 = true := by
  decide +kernel
def t135840 : CertTree := (.conflictDup 3 5 8 10)
theorem t135840_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,9,11,5,2] [] [] t135840 = true := by
  decide +kernel
def t135839 : CertTree := (.branch false t170880 [(2,t170881),(8,t170882)])
theorem t135839_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,11,9,0,5,2] [] [] t135839 = true := by
  dsimp only [t135839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170880_ok,t170881_ok,t170882_ok]
  decide +kernel
def t135838 : CertTree := (.conflictDup 1 3 4 6)
theorem t135838_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,0,9,0,5,2] [] [] t135838 = true := by
  decide +kernel
def t135837 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135837_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,9,0,5,2] [11] [] t135837 = true := by
  decide +kernel
def t135836 : CertTree := (.branch false t170877 [(2,t170878),(3,t170879)])
theorem t135836_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,9,10,11,5,2] [] [] t135836 = true := by
  dsimp only [t135836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170877_ok,t170878_ok,t170879_ok]
  decide +kernel
def t135835 : CertTree := (.conflictDup 3 5 5 7)
theorem t135835_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,9,10,0,5,2] [] [] t135835 = true := by
  decide +kernel
def t135834 : CertTree := (.conflictDup 1 3 4 6)
theorem t135834_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,9,10,0,5,2] [] [] t135834 = true := by
  decide +kernel
def t135833 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135833_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,9,10,0,5,2] [11] [] t135833 = true := by
  decide +kernel
def t135832 : CertTree := (.conflictDup 3 5 8 10)
theorem t135832_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,9,0,11,5,2] [] [] t135832 = true := by
  decide +kernel
def t135831 : CertTree := (.branch false t170874 [(2,t170875),(8,t170876)])
theorem t135831_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,9,11,0,5,2] [] [] t135831 = true := by
  dsimp only [t135831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170874_ok,t170875_ok,t170876_ok]
  decide +kernel
def t135830 : CertTree := (.conflictDup 1 3 4 6)
theorem t135830_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,9,0,0,5,2] [] [] t135830 = true := by
  decide +kernel
def t135829 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135829_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,9,0,0,5,2] [11] [] t135829 = true := by
  decide +kernel
def t135828 : CertTree := (.branch false t170871 [(2,t170872),(6,t170873)])
theorem t135828_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,0,10,11,5,2] [] [] t135828 = true := by
  dsimp only [t135828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170871_ok,t170872_ok,t170873_ok]
  decide +kernel
def t135827 : CertTree := (.branch false t170868 [(2,t170869),(8,t170870)])
theorem t135827_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,11,10,0,5,2] [] [] t135827 = true := by
  dsimp only [t135827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170868_ok,t170869_ok,t170870_ok]
  decide +kernel
def t135826 : CertTree := (.conflictDup 1 3 4 6)
theorem t135826_ok : checkTreeNode 12 85 12 [1,3,11,9,6,8,0,10,0,5,2] [] [] t135826 = true := by
  decide +kernel
def t135825 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135825_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,0,10,0,5,2] [11] [] t135825 = true := by
  decide +kernel
def t135824 : CertTree := (.conflictDup 5 7 8 11)
theorem t135824_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,10,0,11,5,2] [] [] t135824 = true := by
  decide +kernel
def t135823 : CertTree := (.branch false t170865 [(2,t170866),(8,t170867)])
theorem t135823_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,10,11,0,5,2] [] [] t135823 = true := by
  dsimp only [t135823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170865_ok,t170866_ok,t170867_ok]
  decide +kernel
def t135822 : CertTree := (.conflictDup 0 4 4 7)
theorem t135822_ok : checkTreeNode 12 85 12 [1,3,11,9,6,8,10,0,0,5,2] [] [] t135822 = true := by
  decide +kernel
def t135821 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135821_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,10,0,0,5,2] [11] [] t135821 = true := by
  decide +kernel
def t97683 : CertTree := (.branch false t135949 [(2,t135950),(3,t135951),(5,t135952)])
theorem t97683_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,10,8,9,5,2] [] [] t97683 = true := by
  dsimp only [t97683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135949_ok,t135950_ok,t135951_ok,t135952_ok]
  decide +kernel
def t97682 : CertTree := (.conflictDup 4 6 8 11)
theorem t97682_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,0,8,9,5,2] [] [] t97682 = true := by
  decide +kernel
def t97681 : CertTree := (.conflictDup 3 5 8 11)
theorem t97681_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,0,8,9,5,2] [] [] t97681 = true := by
  decide +kernel
def t97680 : CertTree := (.conflictDup 0 3 8 10)
theorem t97680_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,0,8,9,5,2] [] [] t97680 = true := by
  decide +kernel
def t97679 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t97679_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,0,8,9,5,2] [10] [] t97679 = true := by
  decide +kernel
def t97678 : CertTree := (.conflictDup 6 8 8 11)
theorem t97678_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,9,8,10,5,2] [] [] t97678 = true := by
  decide +kernel
def t97677 : CertTree := (.branch false t135945 [(2,t135946),(3,t135947),(8,t135948)])
theorem t97677_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,9,8,0,5,2] [] [] t97677 = true := by
  dsimp only [t97677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135945_ok,t135946_ok,t135947_ok,t135948_ok]
  decide +kernel
def t97676 : CertTree := (.branch false t135941 [(2,t135942),(5,t135943),(8,t135944)])
theorem t97676_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,9,8,0,5,2] [] [] t97676 = true := by
  dsimp only [t97676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135941_ok,t135942_ok,t135943_ok,t135944_ok]
  decide +kernel
def t97675 : CertTree := (.branch false t135937 [(3,t135938),(5,t135939),(8,t135940)])
theorem t97675_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,9,8,0,5,2] [] [] t97675 = true := by
  dsimp only [t97675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135937_ok,t135938_ok,t135939_ok,t135940_ok]
  decide +kernel
def t97674 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97674_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,9,8,0,5,2] [10] [] t97674 = true := by
  decide +kernel
def t97673 : CertTree := (.conflictDup 4 6 8 10)
theorem t97673_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,0,8,10,5,2] [] [] t97673 = true := by
  decide +kernel
def t97672 : CertTree := (.branch false t135933 [(2,t135934),(3,t135935),(8,t135936)])
theorem t97672_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,10,8,0,5,2] [] [] t97672 = true := by
  dsimp only [t97672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135933_ok,t135934_ok,t135935_ok,t135936_ok]
  decide +kernel
def t97671 : CertTree := (.branch false t135929 [(2,t135930),(6,t135931),(8,t135932)])
theorem t97671_ok : checkTreeNode 12 85 11 [1,3,0,10,6,9,0,8,0,5,2] [] [] t97671 = true := by
  dsimp only [t97671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135929_ok,t135930_ok,t135931_ok,t135932_ok]
  decide +kernel
def t97670 : CertTree := (.branch false t135925 [(3,t135926),(6,t135927),(8,t135928)])
theorem t97670_ok : checkTreeNode 12 85 11 [1,3,10,0,6,9,0,8,0,5,2] [] [] t97670 = true := by
  dsimp only [t97670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135925_ok,t135926_ok,t135927_ok,t135928_ok]
  decide +kernel
def t97669 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97669_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,0,8,0,5,2] [10] [] t97669 = true := by
  decide +kernel
def t97668 : CertTree := (.conflictDup 3 5 8 10)
theorem t97668_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,0,8,10,5,2] [] [] t97668 = true := by
  decide +kernel
def t97667 : CertTree := (.branch false t135921 [(2,t135922),(5,t135923),(8,t135924)])
theorem t97667_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,10,8,0,5,2] [] [] t97667 = true := by
  dsimp only [t97667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135921_ok,t135922_ok,t135923_ok,t135924_ok]
  decide +kernel
def t97666 : CertTree := (.branch false t135917 [(2,t135918),(6,t135919),(8,t135920)])
theorem t97666_ok : checkTreeNode 12 85 11 [1,3,0,9,6,10,0,8,0,5,2] [] [] t97666 = true := by
  dsimp only [t97666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135917_ok,t135918_ok,t135919_ok,t135920_ok]
  decide +kernel
def t97665 : CertTree := (.branch false t135913 [(5,t135914),(6,t135915),(8,t135916)])
theorem t97665_ok : checkTreeNode 12 85 11 [1,3,10,9,6,0,0,8,0,5,2] [] [] t97665 = true := by
  dsimp only [t97665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135913_ok,t135914_ok,t135915_ok,t135916_ok]
  decide +kernel
def t97664 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97664_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,0,8,0,5,2] [10] [] t97664 = true := by
  decide +kernel
def t97663 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t97663_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,0,8,10,5,2] [] [] t97663 = true := by
  decide +kernel
def t97662 : CertTree := (.branch false t135909 [(3,t135910),(5,t135911),(8,t135912)])
theorem t97662_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,10,8,0,5,2] [] [] t97662 = true := by
  dsimp only [t97662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135909_ok,t135910_ok,t135911_ok,t135912_ok]
  decide +kernel
def t97661 : CertTree := (.branch false t135905 [(3,t135906),(6,t135907),(8,t135908)])
theorem t97661_ok : checkTreeNode 12 85 11 [1,3,9,0,6,10,0,8,0,5,2] [] [] t97661 = true := by
  dsimp only [t97661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135905_ok,t135906_ok,t135907_ok,t135908_ok]
  decide +kernel
def t97660 : CertTree := (.branch false t135901 [(5,t135902),(6,t135903),(8,t135904)])
theorem t97660_ok : checkTreeNode 12 85 11 [1,3,9,10,6,0,0,8,0,5,2] [] [] t97660 = true := by
  dsimp only [t97660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135901_ok,t135902_ok,t135903_ok,t135904_ok]
  decide +kernel
def t97659 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t97659_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,0,8,0,5,2] [10] [] t97659 = true := by
  decide +kernel
def t97658 : CertTree := (.branch false t135897 [(2,t135898),(3,t135899),(5,t135900)])
theorem t97658_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,10,9,5,2] [] [] t97658 = true := by
  dsimp only [t97658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135897_ok,t135898_ok,t135899_ok,t135900_ok]
  decide +kernel
def t97657 : CertTree := (.conflictDup 4 6 8 11)
theorem t97657_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,0,9,5,2] [] [] t97657 = true := by
  decide +kernel
def t97656 : CertTree := (.conflictDup 3 5 8 11)
theorem t97656_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,0,9,5,2] [] [] t97656 = true := by
  decide +kernel
def t97655 : CertTree := (.conflictDup 0 3 8 10)
theorem t97655_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,0,9,5,2] [] [] t97655 = true := by
  decide +kernel
def t97654 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97654_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,0,9,5,2] [10] [] t97654 = true := by
  decide +kernel
def t97653 : CertTree := (.conflictDup 6 8 8 11)
theorem t97653_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,9,10,5,2] [] [] t97653 = true := by
  decide +kernel
def t97652 : CertTree := (.branch false t135893 [(2,t135894),(3,t135895),(8,t135896)])
theorem t97652_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,9,0,5,2] [] [] t97652 = true := by
  dsimp only [t97652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135893_ok,t135894_ok,t135895_ok,t135896_ok]
  decide +kernel
def t97651 : CertTree := (.branch false t135889 [(2,t135890),(5,t135891),(8,t135892)])
theorem t97651_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,9,0,5,2] [] [] t97651 = true := by
  dsimp only [t97651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135889_ok,t135890_ok,t135891_ok,t135892_ok]
  decide +kernel
def t97650 : CertTree := (.branch false t135885 [(3,t135886),(5,t135887),(8,t135888)])
theorem t97650_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,9,0,5,2] [] [] t97650 = true := by
  dsimp only [t97650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135885_ok,t135886_ok,t135887_ok,t135888_ok]
  decide +kernel
def t97649 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97649_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,9,0,5,2] [10] [] t97649 = true := by
  decide +kernel
def t97648 : CertTree := (.conflictDup 5 7 8 11)
theorem t97648_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,8,0,10,5,2] [] [] t97648 = true := by
  decide +kernel
def t97647 : CertTree := (.branch false t135881 [(2,t135882),(3,t135883),(8,t135884)])
theorem t97647_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,8,10,0,5,2] [] [] t97647 = true := by
  dsimp only [t97647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135881_ok,t135882_ok,t135883_ok,t135884_ok]
  decide +kernel
def t97646 : CertTree := (.branch false t135877 [(2,t135878),(7,t135879),(8,t135880)])
theorem t97646_ok : checkTreeNode 12 85 11 [1,3,0,10,6,9,8,0,0,5,2] [] [] t97646 = true := by
  dsimp only [t97646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135877_ok,t135878_ok,t135879_ok,t135880_ok]
  decide +kernel
def t97645 : CertTree := (.branch false t135873 [(3,t135874),(7,t135875),(8,t135876)])
theorem t97645_ok : checkTreeNode 12 85 11 [1,3,10,0,6,9,8,0,0,5,2] [] [] t97645 = true := by
  dsimp only [t97645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135873_ok,t135874_ok,t135875_ok,t135876_ok]
  decide +kernel
def t97644 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97644_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,8,0,0,5,2] [10] [] t97644 = true := by
  decide +kernel
def t97643 : CertTree := (.conflictDup 3 5 8 10)
theorem t97643_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,8,0,10,5,2] [] [] t97643 = true := by
  decide +kernel
def t97642 : CertTree := (.branch false t135869 [(2,t135870),(5,t135871),(8,t135872)])
theorem t97642_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,8,10,0,5,2] [] [] t97642 = true := by
  dsimp only [t97642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135869_ok,t135870_ok,t135871_ok,t135872_ok]
  decide +kernel
def t97641 : CertTree := (.branch false t135865 [(2,t135866),(7,t135867),(8,t135868)])
theorem t97641_ok : checkTreeNode 12 85 11 [1,3,0,9,6,10,8,0,0,5,2] [] [] t97641 = true := by
  dsimp only [t97641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135865_ok,t135866_ok,t135867_ok,t135868_ok]
  decide +kernel
def t97640 : CertTree := (.branch false t135861 [(5,t135862),(7,t135863),(8,t135864)])
theorem t97640_ok : checkTreeNode 12 85 11 [1,3,10,9,6,0,8,0,0,5,2] [] [] t97640 = true := by
  dsimp only [t97640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135861_ok,t135862_ok,t135863_ok,t135864_ok]
  decide +kernel
def t97639 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97639_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,8,0,0,5,2] [10] [] t97639 = true := by
  decide +kernel
def t97638 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t97638_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,8,0,10,5,2] [] [] t97638 = true := by
  decide +kernel
def t97637 : CertTree := (.branch false t135857 [(3,t135858),(5,t135859),(8,t135860)])
theorem t97637_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,8,10,0,5,2] [] [] t97637 = true := by
  dsimp only [t97637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135857_ok,t135858_ok,t135859_ok,t135860_ok]
  decide +kernel
def t97636 : CertTree := (.branch false t135853 [(3,t135854),(7,t135855),(8,t135856)])
theorem t97636_ok : checkTreeNode 12 85 11 [1,3,9,0,6,10,8,0,0,5,2] [] [] t97636 = true := by
  dsimp only [t97636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135853_ok,t135854_ok,t135855_ok,t135856_ok]
  decide +kernel
def t97635 : CertTree := (.branch false t135849 [(5,t135850),(7,t135851),(8,t135852)])
theorem t97635_ok : checkTreeNode 12 85 11 [1,3,9,10,6,0,8,0,0,5,2] [] [] t97635 = true := by
  dsimp only [t97635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135849_ok,t135850_ok,t135851_ok,t135852_ok]
  decide +kernel
def t97634 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t97634_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,8,0,0,5,2] [10] [] t97634 = true := by
  decide +kernel
def t97633 : CertTree := (.branch false t135845 [(2,t135846),(3,t135847),(6,t135848)])
theorem t97633_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,9,10,5,2] [] [] t97633 = true := by
  dsimp only [t97633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135845_ok,t135846_ok,t135847_ok,t135848_ok]
  decide +kernel
def t97632 : CertTree := (.branch false t135841 [(2,t135842),(3,t135843),(8,t135844)])
theorem t97632_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,10,9,0,5,2] [] [] t97632 = true := by
  dsimp only [t97632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135841_ok,t135842_ok,t135843_ok,t135844_ok]
  decide +kernel
def t97631 : CertTree := (.branch false t135837 [(2,t135838),(6,t135839),(8,t135840)])
theorem t97631_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,0,9,0,5,2] [] [] t97631 = true := by
  dsimp only [t97631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135837_ok,t135838_ok,t135839_ok,t135840_ok]
  decide +kernel
def t97630 : CertTree := (.conflictDup 0 3 4 6)
theorem t97630_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,0,9,0,5,2] [] [] t97630 = true := by
  decide +kernel
def t97629 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97629_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,9,0,5,2] [10] [] t97629 = true := by
  decide +kernel
def t97628 : CertTree := (.conflictDup 5 7 8 11)
theorem t97628_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,0,10,5,2] [] [] t97628 = true := by
  decide +kernel
def t97627 : CertTree := (.branch false t135833 [(2,t135834),(3,t135835),(8,t135836)])
theorem t97627_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,10,0,5,2] [] [] t97627 = true := by
  dsimp only [t97627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135833_ok,t135834_ok,t135835_ok,t135836_ok]
  decide +kernel
def t97626 : CertTree := (.branch false t135829 [(2,t135830),(7,t135831),(8,t135832)])
theorem t97626_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,9,0,0,5,2] [] [] t97626 = true := by
  dsimp only [t97626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135829_ok,t135830_ok,t135831_ok,t135832_ok]
  decide +kernel
def t97625 : CertTree := (.conflictDup 0 3 4 6)
theorem t97625_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,9,0,0,5,2] [] [] t97625 = true := by
  decide +kernel
def t97624 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97624_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,0,0,5,2] [10] [] t97624 = true := by
  decide +kernel
def t97623 : CertTree := (.conflictDup 3 5 8 10)
theorem t97623_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,0,10,5,2] [] [] t97623 = true := by
  decide +kernel
def t97622 : CertTree := (.branch false t135825 [(2,t135826),(6,t135827),(8,t135828)])
theorem t97622_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,10,0,5,2] [] [] t97622 = true := by
  dsimp only [t97622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135825_ok,t135826_ok,t135827_ok,t135828_ok]
  decide +kernel
def t97621 : CertTree := (.branch false t135821 [(2,t135822),(7,t135823),(8,t135824)])
theorem t97621_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,10,0,0,5,2] [] [] t97621 = true := by
  dsimp only [t97621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135821_ok,t135822_ok,t135823_ok,t135824_ok]
  decide +kernel
def t97620 : CertTree := (.conflictDup 0 3 4 6)
theorem t97620_ok : checkTreeNode 12 85 11 [1,3,10,9,6,8,0,0,0,5,2] [] [] t97620 = true := by
  decide +kernel
def t97619 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97619_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,0,0,5,2] [10] [] t97619 = true := by
  decide +kernel
def t59941 : CertTree := (.branch false t97679 [(2,t97680),(3,t97681),(5,t97682),(6,t97683)])
theorem t59941_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,8,9,5,2] [] [] t59941 = true := by
  dsimp only [t59941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97679_ok,t97680_ok,t97681_ok,t97682_ok,t97683_ok]
  decide +kernel
def t59940 : CertTree := (.branch false t97674 [(2,t97675),(3,t97676),(5,t97677),(8,t97678)])
theorem t59940_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,9,8,0,5,2] [] [] t59940 = true := by
  dsimp only [t59940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97674_ok,t97675_ok,t97676_ok,t97677_ok,t97678_ok]
  decide +kernel
def t59939 : CertTree := (.branch false t97669 [(2,t97670),(3,t97671),(6,t97672),(8,t97673)])
theorem t59939_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,0,8,0,5,2] [] [] t59939 = true := by
  dsimp only [t59939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97669_ok,t97670_ok,t97671_ok,t97672_ok,t97673_ok]
  decide +kernel
def t59938 : CertTree := (.branch false t97664 [(2,t97665),(5,t97666),(6,t97667),(8,t97668)])
theorem t59938_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,0,8,0,5,2] [] [] t59938 = true := by
  dsimp only [t59938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97664_ok,t97665_ok,t97666_ok,t97667_ok,t97668_ok]
  decide +kernel
def t59937 : CertTree := (.branch false t97659 [(3,t97660),(5,t97661),(6,t97662),(8,t97663)])
theorem t59937_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,0,8,0,5,2] [] [] t59937 = true := by
  dsimp only [t59937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97659_ok,t97660_ok,t97661_ok,t97662_ok,t97663_ok]
  decide +kernel
def t59936 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59936_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,8,0,5,2] [9] [] t59936 = true := by
  decide +kernel
def t59935 : CertTree := (.branch false t97654 [(2,t97655),(3,t97656),(5,t97657),(7,t97658)])
theorem t59935_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,0,9,5,2] [] [] t59935 = true := by
  dsimp only [t59935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97654_ok,t97655_ok,t97656_ok,t97657_ok,t97658_ok]
  decide +kernel
def t59934 : CertTree := (.branch false t97649 [(2,t97650),(3,t97651),(5,t97652),(8,t97653)])
theorem t59934_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,9,0,5,2] [] [] t59934 = true := by
  dsimp only [t59934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97649_ok,t97650_ok,t97651_ok,t97652_ok,t97653_ok]
  decide +kernel
def t59933 : CertTree := (.branch false t97644 [(2,t97645),(3,t97646),(7,t97647),(8,t97648)])
theorem t59933_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,8,0,0,5,2] [] [] t59933 = true := by
  dsimp only [t59933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97644_ok,t97645_ok,t97646_ok,t97647_ok,t97648_ok]
  decide +kernel
def t59932 : CertTree := (.branch false t97639 [(2,t97640),(5,t97641),(7,t97642),(8,t97643)])
theorem t59932_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,8,0,0,5,2] [] [] t59932 = true := by
  dsimp only [t59932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97639_ok,t97640_ok,t97641_ok,t97642_ok,t97643_ok]
  decide +kernel
def t59931 : CertTree := (.branch false t97634 [(3,t97635),(5,t97636),(7,t97637),(8,t97638)])
theorem t59931_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,8,0,0,5,2] [] [] t59931 = true := by
  dsimp only [t59931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97634_ok,t97635_ok,t97636_ok,t97637_ok,t97638_ok]
  decide +kernel
def t59930 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t59930_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,0,0,5,2] [9] [] t59930 = true := by
  decide +kernel
def t59929 : CertTree := (.conflictDup 4 6 8 10)
theorem t59929_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,0,9,5,2] [] [] t59929 = true := by
  decide +kernel
def t59928 : CertTree := (.branch false t97629 [(2,t97630),(3,t97631),(6,t97632),(8,t97633)])
theorem t59928_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,9,0,5,2] [] [] t59928 = true := by
  dsimp only [t59928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97629_ok,t97630_ok,t97631_ok,t97632_ok,t97633_ok]
  decide +kernel
def t59927 : CertTree := (.branch false t97624 [(2,t97625),(3,t97626),(7,t97627),(8,t97628)])
theorem t59927_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,9,0,0,5,2] [] [] t59927 = true := by
  dsimp only [t59927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97624_ok,t97625_ok,t97626_ok,t97627_ok,t97628_ok]
  decide +kernel
def t59926 : CertTree := (.branch false t97619 [(2,t97620),(6,t97621),(7,t97622),(8,t97623)])
theorem t59926_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,0,0,0,5,2] [] [] t59926 = true := by
  dsimp only [t59926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97619_ok,t97620_ok,t97621_ok,t97622_ok,t97623_ok]
  decide +kernel
def t59925 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t59925_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,0,0,0,5,2] [] [] t59925 = true := by
  decide +kernel
def t59924 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t59924_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,0,0,5,2] [9] [] t59924 = true := by
  decide +kernel
def t31683 : CertTree := (.branch false t59936 [(2,t59937),(3,t59938),(5,t59939),(6,t59940),(8,t59941)])
theorem t31683_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,8,0,5,2] [] [] t31683 = true := by
  dsimp only [t31683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59936_ok,t59937_ok,t59938_ok,t59939_ok,t59940_ok,t59941_ok]
  decide +kernel
def t31682 : CertTree := (.branch false t59930 [(2,t59931),(3,t59932),(5,t59933),(7,t59934),(8,t59935)])
theorem t31682_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,0,0,5,2] [] [] t31682 = true := by
  dsimp only [t31682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59930_ok,t59931_ok,t59932_ok,t59933_ok,t59934_ok,t59935_ok]
  decide +kernel
def t31681 : CertTree := (.branch false t59924 [(2,t59925),(3,t59926),(6,t59927),(7,t59928),(8,t59929)])
theorem t31681_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,0,0,5,2] [] [] t31681 = true := by
  dsimp only [t31681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59924_ok,t59925_ok,t59926_ok,t59927_ok,t59928_ok,t59929_ok]
  decide +kernel
end Pure12L85
