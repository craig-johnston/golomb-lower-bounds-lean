import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211145 : CertTree := (.conflictDup 2 5 8 11)
theorem t211145_ok : checkTreeNode 12 85 19 [1,7,4,13,10,5,14,2,18,6,3] [] [] t211145 = true := by
  decide +kernel
def t211144 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211144_ok : checkTreeNode 12 85 19 [1,7,4,13,10,5,14,2,0,6,3] [18] [] t211144 = true := by
  decide +kernel
def t210956 : CertTree := (.branch false t211144 [(8,t211145)])
theorem t210956_ok : checkTreeNode 12 85 18 [1,7,4,13,10,5,14,2,0,6,3] [] [] t210956 = true := by
  dsimp only [t210956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211144_ok,t211145_ok]
  decide +kernel
def t210309 : CertTree := (.advance 2 4 t210956)
theorem t210309_ok : checkTreeNode 12 85 17 [1,7,4,13,10,5,14,2,0,6,3] [] [] t210309 = true := by
  dsimp only [t210309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210956_ok]
  decide +kernel
def t208640 : CertTree := (.advance 6 8 t210309)
theorem t208640_ok : checkTreeNode 12 85 16 [1,7,4,13,10,5,14,2,0,6,3] [] [] t208640 = true := by
  dsimp only [t208640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210309_ok]
  decide +kernel
def t208639 : CertTree := (.conflictDup 4 7 7 11)
theorem t208639_ok : checkTreeNode 12 85 16 [1,8,4,0,6,5,15,2,14,7,3] [] [] t208639 = true := by
  decide +kernel
def t208638 : CertTree := (.conflictDup 3 5 8 10)
theorem t208638_ok : checkTreeNode 12 85 16 [1,8,4,15,6,5,0,2,14,7,3] [] [] t208638 = true := by
  decide +kernel
def t208637 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208637_ok : checkTreeNode 12 85 16 [1,8,4,0,6,5,0,2,14,7,3] [15] [] t208637 = true := by
  decide +kernel
def t208636 : CertTree := (.conflictDup 4 7 8 11)
theorem t208636_ok : checkTreeNode 12 85 16 [1,8,4,0,6,5,14,2,15,7,3] [] [] t208636 = true := by
  decide +kernel
def t208635 : CertTree := (.conflictDup 3 5 5 8)
theorem t208635_ok : checkTreeNode 12 85 16 [1,8,4,15,6,5,14,2,0,7,3] [] [] t208635 = true := by
  decide +kernel
def t208634 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208634_ok : checkTreeNode 12 85 16 [1,8,4,0,6,5,14,2,0,7,3] [15] [] t208634 = true := by
  decide +kernel
def t208633 : CertTree := (.conflictDup 5 7 8 10)
theorem t208633_ok : checkTreeNode 12 85 16 [1,8,4,0,5,6,15,2,14,7,3] [] [] t208633 = true := by
  decide +kernel
def t208632 : CertTree := (.conflictDup 2 5 8 11)
theorem t208632_ok : checkTreeNode 12 85 16 [1,8,4,15,5,6,0,2,14,7,3] [] [] t208632 = true := by
  decide +kernel
def t208631 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208631_ok : checkTreeNode 12 85 16 [1,8,4,0,5,6,0,2,14,7,3] [15] [] t208631 = true := by
  decide +kernel
def t208630 : CertTree := (.conflictDup 4 7 8 11)
theorem t208630_ok : checkTreeNode 12 85 16 [1,8,4,0,5,6,14,2,15,7,3] [] [] t208630 = true := by
  decide +kernel
def t208629 : CertTree := (.conflictDup 3 5 5 7)
theorem t208629_ok : checkTreeNode 12 85 16 [1,8,4,15,5,6,14,2,0,7,3] [] [] t208629 = true := by
  decide +kernel
def t208628 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208628_ok : checkTreeNode 12 85 16 [1,8,4,0,5,6,14,2,0,7,3] [15] [] t208628 = true := by
  decide +kernel
def t202932 : CertTree := (.conflictDup 3 5 8 11)
theorem t202932_ok : checkTreeNode 12 85 15 [1,7,4,13,10,5,0,2,14,6,3] [] [] t202932 = true := by
  decide +kernel
def t202931 : CertTree := (.advance 4 6 t208640)
theorem t202931_ok : checkTreeNode 12 85 15 [1,7,4,13,10,5,14,2,0,6,3] [] [] t202931 = true := by
  dsimp only [t202931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208640_ok]
  decide +kernel
def t202930 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202930_ok : checkTreeNode 12 85 15 [1,7,4,13,10,5,0,2,0,6,3] [14] [] t202930 = true := by
  decide +kernel
def t202929 : CertTree := (.branch false t208637 [(3,t208638),(6,t208639)])
theorem t202929_ok : checkTreeNode 12 85 15 [1,8,4,0,6,5,0,2,14,7,3] [] [] t202929 = true := by
  dsimp only [t202929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208637_ok,t208638_ok,t208639_ok]
  decide +kernel
def t202928 : CertTree := (.branch false t208634 [(3,t208635),(8,t208636)])
theorem t202928_ok : checkTreeNode 12 85 15 [1,8,4,0,6,5,14,2,0,7,3] [] [] t202928 = true := by
  dsimp only [t202928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208634_ok,t208635_ok,t208636_ok]
  decide +kernel
def t202927 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t202927_ok : checkTreeNode 12 85 15 [1,8,4,14,6,5,0,2,0,7,3] [] [] t202927 = true := by
  decide +kernel
def t202926 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t202926_ok : checkTreeNode 12 85 15 [1,8,4,0,6,5,0,2,0,7,3] [14] [] t202926 = true := by
  decide +kernel
def t202925 : CertTree := (.branch false t208631 [(3,t208632),(6,t208633)])
theorem t202925_ok : checkTreeNode 12 85 15 [1,8,4,0,5,6,0,2,14,7,3] [] [] t202925 = true := by
  dsimp only [t202925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208631_ok,t208632_ok,t208633_ok]
  decide +kernel
def t202924 : CertTree := (.branch false t208628 [(3,t208629),(8,t208630)])
theorem t202924_ok : checkTreeNode 12 85 15 [1,8,4,0,5,6,14,2,0,7,3] [] [] t202924 = true := by
  dsimp only [t202924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208628_ok,t208629_ok,t208630_ok]
  decide +kernel
def t202923 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t202923_ok : checkTreeNode 12 85 15 [1,8,4,14,5,6,0,2,0,7,3] [] [] t202923 = true := by
  decide +kernel
def t202922 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t202922_ok : checkTreeNode 12 85 15 [1,8,4,0,5,6,0,2,0,7,3] [14] [] t202922 = true := by
  decide +kernel
def t189777 : CertTree := (.conflictDup 5 8 8 11)
theorem t189777_ok : checkTreeNode 12 85 14 [1,10,4,0,6,12,7,2,13,5,3] [] [] t189777 = true := by
  decide +kernel
def t189776 : CertTree := (.conflictDup 3 5 5 7)
theorem t189776_ok : checkTreeNode 12 85 14 [1,10,4,13,6,12,7,2,0,5,3] [] [] t189776 = true := by
  decide +kernel
def t189775 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189775_ok : checkTreeNode 12 85 14 [1,10,4,0,6,12,7,2,0,5,3] [13] [] t189775 = true := by
  decide +kernel
def t189774 : CertTree := (.conflictDup 4 6 7 9)
theorem t189774_ok : checkTreeNode 12 85 14 [1,7,4,0,10,5,0,2,13,6,3] [] [] t189774 = true := by
  decide +kernel
def t189773 : CertTree := (.conflictDup 4 6 6 8)
theorem t189773_ok : checkTreeNode 12 85 14 [1,7,4,0,10,5,13,2,0,6,3] [] [] t189773 = true := by
  decide +kernel
def t189772 : CertTree := (.branch false t202930 [(6,t202931),(8,t202932)])
theorem t189772_ok : checkTreeNode 12 85 14 [1,7,4,13,10,5,0,2,0,6,3] [] [] t189772 = true := by
  dsimp only [t189772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202930_ok,t202931_ok,t202932_ok]
  decide +kernel
def t189771 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t189771_ok : checkTreeNode 12 85 14 [1,7,4,0,10,5,0,2,0,6,3] [13] [] t189771 = true := by
  decide +kernel
def t189770 : CertTree := (.branch false t202926 [(3,t202927),(6,t202928),(8,t202929)])
theorem t189770_ok : checkTreeNode 12 85 14 [1,8,4,0,6,5,0,2,0,7,3] [] [] t189770 = true := by
  dsimp only [t189770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202926_ok,t202927_ok,t202928_ok,t202929_ok]
  decide +kernel
def t189769 : CertTree := (.conflictDup 4 6 7 9)
theorem t189769_ok : checkTreeNode 12 85 14 [1,7,4,0,5,10,0,2,13,6,3] [] [] t189769 = true := by
  decide +kernel
def t189768 : CertTree := (.conflictDup 4 6 6 8)
theorem t189768_ok : checkTreeNode 12 85 14 [1,7,4,0,5,10,13,2,0,6,3] [] [] t189768 = true := by
  decide +kernel
def t189767 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t189767_ok : checkTreeNode 12 85 14 [1,7,4,13,5,10,0,2,0,6,3] [] [] t189767 = true := by
  decide +kernel
def t189766 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t189766_ok : checkTreeNode 12 85 14 [1,7,4,0,5,10,0,2,0,6,3] [13] [] t189766 = true := by
  decide +kernel
def t189765 : CertTree := (.branch false t202922 [(3,t202923),(6,t202924),(8,t202925)])
theorem t189765_ok : checkTreeNode 12 85 14 [1,8,4,0,5,6,0,2,0,7,3] [] [] t189765 = true := by
  dsimp only [t189765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202922_ok,t202923_ok,t202924_ok,t202925_ok]
  decide +kernel
def t163581 : CertTree := (.conflictDup 1 3 7 9)
theorem t163581_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,7,2,12,5,3] [] [] t163581 = true := by
  decide +kernel
def t163580 : CertTree := (.branch false t189775 [(3,t189776),(8,t189777)])
theorem t163580_ok : checkTreeNode 12 85 13 [1,10,4,0,6,12,7,2,0,5,3] [] [] t163580 = true := by
  dsimp only [t163580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189775_ok,t189776_ok,t189777_ok]
  decide +kernel
def t163579 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t163579_ok : checkTreeNode 12 85 13 [1,10,4,12,6,0,7,2,0,5,3] [] [] t163579 = true := by
  decide +kernel
def t163578 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163578_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,7,2,0,5,3] [12] [] t163578 = true := by
  decide +kernel
def t163577 : CertTree := (.branch false t189771 [(3,t189772),(6,t189773),(8,t189774)])
theorem t163577_ok : checkTreeNode 12 85 13 [1,7,4,0,10,5,0,2,0,6,3] [] [] t163577 = true := by
  dsimp only [t163577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189771_ok,t189772_ok,t189773_ok,t189774_ok]
  decide +kernel
def t163576 : CertTree := (.advance 0 3 t189770)
theorem t163576_ok : checkTreeNode 12 85 13 [1,8,4,0,6,5,0,2,0,7,3] [] [] t163576 = true := by
  dsimp only [t163576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189770_ok]
  decide +kernel
def t163575 : CertTree := (.branch false t189766 [(3,t189767),(6,t189768),(8,t189769)])
theorem t163575_ok : checkTreeNode 12 85 13 [1,7,4,0,5,10,0,2,0,6,3] [] [] t163575 = true := by
  dsimp only [t163575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189766_ok,t189767_ok,t189768_ok,t189769_ok]
  decide +kernel
def t163574 : CertTree := (.advance 0 3 t189765)
theorem t163574_ok : checkTreeNode 12 85 13 [1,8,4,0,5,6,0,2,0,7,3] [] [] t163574 = true := by
  dsimp only [t163574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189765_ok]
  decide +kernel
def t125942 : CertTree := (.branch false t163578 [(3,t163579),(5,t163580),(8,t163581)])
theorem t125942_ok : checkTreeNode 12 85 12 [1,10,4,0,6,0,7,2,0,5,3] [] [] t125942 = true := by
  dsimp only [t125942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163578_ok,t163579_ok,t163580_ok,t163581_ok]
  decide +kernel
def t125941 : CertTree := (.advance 0 3 t163577)
theorem t125941_ok : checkTreeNode 12 85 12 [1,7,4,0,10,5,0,2,0,6,3] [] [] t125941 = true := by
  dsimp only [t125941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163577_ok]
  decide +kernel
def t125940 : CertTree := (.advance 1 3 t163576)
theorem t125940_ok : checkTreeNode 12 85 12 [1,8,4,0,6,5,0,2,0,7,3] [] [] t125940 = true := by
  dsimp only [t125940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163576_ok]
  decide +kernel
def t125939 : CertTree := (.advance 0 3 t163575)
theorem t125939_ok : checkTreeNode 12 85 12 [1,7,4,0,5,10,0,2,0,6,3] [] [] t125939 = true := by
  dsimp only [t125939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163575_ok]
  decide +kernel
def t125938 : CertTree := (.advance 1 3 t163574)
theorem t125938_ok : checkTreeNode 12 85 12 [1,8,4,0,5,6,0,2,0,7,3] [] [] t125938 = true := by
  dsimp only [t125938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163574_ok]
  decide +kernel
def t88960 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88960_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,7,2,10,5,3] [] [] t88960 = true := by
  decide +kernel
def t88959 : CertTree := (.dual 10001 [(556,p 0x2e5a502d2712930f1883162882),(555,p 0x172d2814938d1483122082)] [])
theorem t88959_ok : checkTreeNode 12 85 11 [1,0,4,0,6,10,7,2,0,5,3] [] [] t88959 = true := by
  decide +kernel
def t88958 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t88958_ok : checkTreeNode 12 85 11 [1,0,4,10,6,0,7,2,0,5,3] [] [] t88958 = true := by
  decide +kernel
def t88957 : CertTree := (.advance 0 2 t125942)
theorem t88957_ok : checkTreeNode 12 85 11 [1,10,4,0,6,0,7,2,0,5,3] [] [] t88957 = true := by
  dsimp only [t88957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125942_ok]
  decide +kernel
def t88956 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88956_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,7,2,0,5,3] [10] [] t88956 = true := by
  decide +kernel
def t88955 : CertTree := (.conflictDup 0 3 7 9)
theorem t88955_ok : checkTreeNode 12 85 11 [1,7,4,0,0,5,0,2,10,6,3] [] [] t88955 = true := by
  decide +kernel
def t88954 : CertTree := (.conflictDup 0 3 6 8)
theorem t88954_ok : checkTreeNode 12 85 11 [1,7,4,0,0,5,10,2,0,6,3] [] [] t88954 = true := by
  decide +kernel
def t88953 : CertTree := (.advance 1 3 t125941)
theorem t88953_ok : checkTreeNode 12 85 11 [1,7,4,0,10,5,0,2,0,6,3] [] [] t88953 = true := by
  dsimp only [t88953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125941_ok]
  decide +kernel
def t88952 : CertTree := (.dual 10001 [(526,p 0x172d282641cc3462902946),(527,p 0x172d282241cc3462902946),(526,p 0xb96941120e61a2948),(3158,p 0x739c294a)] [])
theorem t88952_ok : checkTreeNode 12 85 11 [1,7,4,10,0,5,0,2,0,6,3] [] [] t88952 = true := by
  decide +kernel
def t88951 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88951_ok : checkTreeNode 12 85 11 [1,7,4,0,0,5,0,2,0,6,3] [10] [] t88951 = true := by
  decide +kernel
def t88950 : CertTree := (.advance 4 6 t125940)
theorem t88950_ok : checkTreeNode 12 85 11 [1,8,4,0,6,5,0,2,0,7,3] [] [] t88950 = true := by
  dsimp only [t88950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125940_ok]
  decide +kernel
def t88949 : CertTree := (.conflictDup 0 3 7 9)
theorem t88949_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,0,2,10,6,3] [] [] t88949 = true := by
  decide +kernel
def t88948 : CertTree := (.conflictDup 0 3 6 8)
theorem t88948_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,10,2,0,6,3] [] [] t88948 = true := by
  decide +kernel
def t88947 : CertTree := (.advance 1 3 t125939)
theorem t88947_ok : checkTreeNode 12 85 11 [1,7,4,0,5,10,0,2,0,6,3] [] [] t88947 = true := by
  dsimp only [t88947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125939_ok]
  decide +kernel
def t88946 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t88946_ok : checkTreeNode 12 85 11 [1,7,4,10,5,0,0,2,0,6,3] [] [] t88946 = true := by
  decide +kernel
def t88945 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88945_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,0,2,0,6,3] [10] [] t88945 = true := by
  decide +kernel
def t88944 : CertTree := (.advance 4 6 t125938)
theorem t88944_ok : checkTreeNode 12 85 11 [1,8,4,0,5,6,0,2,0,7,3] [] [] t88944 = true := by
  dsimp only [t88944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125938_ok]
  decide +kernel
def t52911 : CertTree := (.dual 10001 [(263,p 0x1724e610728f1883162882),(790,p 0x1320e60e728d1483122082),(789,p 0x2239cc14840e1882)] [])
theorem t52911_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,0,2,9,5,3] [] [] t52911 = true := by
  decide +kernel
def t52910 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t52910_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,9,2,0,5,3] [] [] t52910 = true := by
  decide +kernel
def t52909 : CertTree := (.conflictDup 2 4 4 6)
theorem t52909_ok : checkTreeNode 12 85 10 [1,0,4,9,7,6,0,2,0,5,3] [] [] t52909 = true := by
  decide +kernel
def t52908 : CertTree := (.conflictDup 1 3 4 6)
theorem t52908_ok : checkTreeNode 12 85 10 [1,9,4,0,7,6,0,2,0,5,3] [] [] t52908 = true := by
  decide +kernel
def t52907 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52907_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,0,2,0,5,3] [9] [] t52907 = true := by
  decide +kernel
def t52906 : CertTree := (.conflictDup 2 4 7 9)
theorem t52906_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,2,9,5,3] [] [] t52906 = true := by
  decide +kernel
def t52905 : CertTree := (.conflictDup 2 4 6 8)
theorem t52905_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,9,2,0,5,3] [] [] t52905 = true := by
  decide +kernel
def t52904 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t52904_ok : checkTreeNode 12 85 10 [1,0,4,7,9,6,0,2,0,5,3] [] [] t52904 = true := by
  decide +kernel
def t52903 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t52903_ok : checkTreeNode 12 85 10 [1,9,4,7,0,6,0,2,0,5,3] [] [] t52903 = true := by
  decide +kernel
def t52902 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52902_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,2,0,5,3] [9] [] t52902 = true := by
  decide +kernel
def t52901 : CertTree := (.branch false t88956 [(1,t88957),(3,t88958),(5,t88959),(8,t88960)])
theorem t52901_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,2,0,5,3] [] [] t52901 = true := by
  dsimp only [t52901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88956_ok,t88957_ok,t88958_ok,t88959_ok,t88960_ok]
  decide +kernel
def t52900 : CertTree := (.dual 10001 [(263,p 0x1724e610728f1883162882),(790,p 0x1320e60e728d1483122082),(789,p 0x2239cc14840e1882)] [])
theorem t52900_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,0,2,9,5,3] [] [] t52900 = true := by
  decide +kernel
def t52899 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t52899_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,9,2,0,5,3] [] [] t52899 = true := by
  decide +kernel
def t52898 : CertTree := (.conflictDup 2 4 4 6)
theorem t52898_ok : checkTreeNode 12 85 10 [1,0,4,9,6,7,0,2,0,5,3] [] [] t52898 = true := by
  decide +kernel
def t52897 : CertTree := (.conflictDup 1 3 4 6)
theorem t52897_ok : checkTreeNode 12 85 10 [1,9,4,0,6,7,0,2,0,5,3] [] [] t52897 = true := by
  decide +kernel
def t52896 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52896_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,0,2,0,5,3] [9] [] t52896 = true := by
  decide +kernel
def t52895 : CertTree := (.branch false t88951 [(3,t88952),(4,t88953),(6,t88954),(8,t88955)])
theorem t52895_ok : checkTreeNode 12 85 10 [1,7,4,0,0,5,0,2,0,6,3] [] [] t52895 = true := by
  dsimp only [t52895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88951_ok,t88952_ok,t88953_ok,t88954_ok,t88955_ok]
  decide +kernel
def t52894 : CertTree := (.advance 9 11 t88950)
theorem t52894_ok : checkTreeNode 12 85 10 [1,8,4,0,6,5,0,2,0,7,3] [] [] t52894 = true := by
  dsimp only [t52894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88950_ok]
  decide +kernel
def t52893 : CertTree := (.branch false t88945 [(3,t88946),(5,t88947),(6,t88948),(8,t88949)])
theorem t52893_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,0,2,0,6,3] [] [] t52893 = true := by
  dsimp only [t52893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88945_ok,t88946_ok,t88947_ok,t88948_ok,t88949_ok]
  decide +kernel
def t52892 : CertTree := (.advance 9 11 t88944)
theorem t52892_ok : checkTreeNode 12 85 10 [1,8,4,0,5,6,0,2,0,7,3] [] [] t52892 = true := by
  dsimp only [t52892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88944_ok]
  decide +kernel
def t28014 : CertTree := (.branch false t52907 [(1,t52908),(3,t52909),(6,t52910),(8,t52911)])
theorem t28014_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,0,2,0,5,3] [] [] t28014 = true := by
  dsimp only [t28014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52907_ok,t52908_ok,t52909_ok,t52910_ok,t52911_ok]
  decide +kernel
def t28013 : CertTree := (.branch false t52902 [(1,t52903),(4,t52904),(6,t52905),(8,t52906)])
theorem t28013_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,0,2,0,5,3] [] [] t28013 = true := by
  dsimp only [t28013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52902_ok,t52903_ok,t52904_ok,t52905_ok,t52906_ok]
  decide +kernel
def t28012 : CertTree := (.advance 6 8 t52901)
theorem t28012_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,7,2,0,5,3] [] [] t28012 = true := by
  dsimp only [t28012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52901_ok]
  decide +kernel
def t28011 : CertTree := (.branch false t52896 [(1,t52897),(3,t52898),(6,t52899),(8,t52900)])
theorem t28011_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,0,2,0,5,3] [] [] t28011 = true := by
  dsimp only [t28011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52896_ok,t52897_ok,t52898_ok,t52899_ok,t52900_ok]
  decide +kernel
def t28010 : CertTree := (.dual 10000 [(122,p 0x1728e610728d1883122082),(488,p 0x1120e60e728d1883122082),(488,p 0x1120e60e728d10830e1882),(487,p 0x890730d10830e1882),(610,p 0x88e730910830e1882)] [])
theorem t28010_ok : checkTreeNode 12 85 9 [1,0,4,0,7,5,0,2,8,6,3] [] [] t28010 = true := by
  decide +kernel
def t28009 : CertTree := (.dual 10005 [(429,p 0x5cb4a05a4e2d2616929120831a3082),(238,p 0x5cb4a05a4e2d261692911883162882),(285,p 0x10840a1082),(1619,p 0xa1082)] [])
theorem t28009_ok : checkTreeNode 12 85 9 [1,0,4,0,7,5,8,2,0,6,3] [] [] t28009 = true := by
  decide +kernel
def t28008 : CertTree := (.conflictDup 2 4 4 6)
theorem t28008_ok : checkTreeNode 12 85 9 [1,0,4,8,7,5,0,2,0,6,3] [] [] t28008 = true := by
  decide +kernel
def t28007 : CertTree := (.conflictDup 0 2 9 11)
theorem t28007_ok : checkTreeNode 12 85 9 [1,8,4,0,7,5,0,2,0,6,3] [] [] t28007 = true := by
  decide +kernel
def t28006 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t28006_ok : checkTreeNode 12 85 9 [1,0,4,0,7,5,0,2,0,6,3] [8] [] t28006 = true := by
  decide +kernel
def t28005 : CertTree := (.advance 9 11 t52895)
theorem t28005_ok : checkTreeNode 12 85 9 [1,7,4,0,0,5,0,2,0,6,3] [] [] t28005 = true := by
  dsimp only [t28005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52895_ok]
  decide +kernel
def t28004 : CertTree := (.conflictDup 7 9 9 11)
theorem t28004_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,0,2,8,7,3] [] [] t28004 = true := by
  decide +kernel
def t28003 : CertTree := (.conflictDup 6 8 9 11)
theorem t28003_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,8,2,0,7,3] [] [] t28003 = true := by
  decide +kernel
def t28002 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t28002_ok : checkTreeNode 12 85 9 [1,0,4,8,6,5,0,2,0,7,3] [] [] t28002 = true := by
  decide +kernel
def t28001 : CertTree := (.advance 0 2 t52894)
theorem t28001_ok : checkTreeNode 12 85 9 [1,8,4,0,6,5,0,2,0,7,3] [] [] t28001 = true := by
  dsimp only [t28001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52894_ok]
  decide +kernel
def t28000 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t28000_ok : checkTreeNode 12 85 9 [1,0,4,0,6,5,0,2,0,7,3] [8] [] t28000 = true := by
  decide +kernel
def t27999 : CertTree := (.conflictDup 0 3 9 11)
theorem t27999_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,2,0,8,3] [] [] t27999 = true := by
  decide +kernel
def t27998 : CertTree := (.conflictDup 1 3 7 9)
theorem t27998_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,2,8,0,3] [] [] t27998 = true := by
  decide +kernel
def t27997 : CertTree := (.conflictDup 1 3 6 8)
theorem t27997_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,8,2,0,0,3] [] [] t27997 = true := by
  decide +kernel
def t27996 : CertTree := (.dual 9999 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108)] [])
theorem t27996_ok : checkTreeNode 12 85 9 [1,6,4,0,8,5,0,2,0,0,3] [] [] t27996 = true := by
  decide +kernel
def t27995 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t27995_ok : checkTreeNode 12 85 9 [1,6,4,8,0,5,0,2,0,0,3] [] [] t27995 = true := by
  decide +kernel
def t27994 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t27994_ok : checkTreeNode 12 85 9 [1,6,4,0,0,5,0,2,0,0,3] [8] [] t27994 = true := by
  decide +kernel
def t27993 : CertTree := (.dual 10000 [(122,p 0x1728e610728d1883122082),(488,p 0x1120e60e728d1883122082),(488,p 0x1120e60e728d10830e1882),(487,p 0x890730d10830e1882),(610,p 0x88e730910830e1882)] [])
theorem t27993_ok : checkTreeNode 12 85 9 [1,0,4,0,5,7,0,2,8,6,3] [] [] t27993 = true := by
  decide +kernel
def t27992 : CertTree := (.dual 10005 [(429,p 0x5cb4a05a4e2d2616929120831a3082),(238,p 0x5cb4a05a4e2d261692911883162882),(285,p 0x10840a1082),(1619,p 0xa1082)] [])
theorem t27992_ok : checkTreeNode 12 85 9 [1,0,4,0,5,7,8,2,0,6,3] [] [] t27992 = true := by
  decide +kernel
def t27991 : CertTree := (.conflictDup 2 4 4 6)
theorem t27991_ok : checkTreeNode 12 85 9 [1,0,4,8,5,7,0,2,0,6,3] [] [] t27991 = true := by
  decide +kernel
def t27990 : CertTree := (.conflictDup 0 2 9 11)
theorem t27990_ok : checkTreeNode 12 85 9 [1,8,4,0,5,7,0,2,0,6,3] [] [] t27990 = true := by
  decide +kernel
def t27989 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t27989_ok : checkTreeNode 12 85 9 [1,0,4,0,5,7,0,2,0,6,3] [8] [] t27989 = true := by
  decide +kernel
def t27988 : CertTree := (.advance 9 11 t52893)
theorem t27988_ok : checkTreeNode 12 85 9 [1,7,4,0,5,0,0,2,0,6,3] [] [] t27988 = true := by
  dsimp only [t27988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52893_ok]
  decide +kernel
def t27987 : CertTree := (.conflictDup 7 9 9 11)
theorem t27987_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,0,2,8,7,3] [] [] t27987 = true := by
  decide +kernel
def t27986 : CertTree := (.conflictDup 6 8 9 11)
theorem t27986_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,8,2,0,7,3] [] [] t27986 = true := by
  decide +kernel
def t27985 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t27985_ok : checkTreeNode 12 85 9 [1,0,4,8,5,6,0,2,0,7,3] [] [] t27985 = true := by
  decide +kernel
def t27984 : CertTree := (.advance 0 2 t52892)
theorem t27984_ok : checkTreeNode 12 85 9 [1,8,4,0,5,6,0,2,0,7,3] [] [] t27984 = true := by
  dsimp only [t27984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52892_ok]
  decide +kernel
def t27983 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t27983_ok : checkTreeNode 12 85 9 [1,0,4,0,5,6,0,2,0,7,3] [8] [] t27983 = true := by
  decide +kernel
def t14122 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t14122_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,2,7,5,3] [] [] t14122 = true := by
  decide +kernel
def t14121 : CertTree := (.dual 10002 [(268,p 0xb96940b49c5a4c4d120831a3082),(357,p 0xb96940b49c524c44d1883122082),(1295,p 0x264a5034910830e1882)] [])
theorem t14121_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,7,2,0,5,3] [] [] t14121 = true := by
  decide +kernel
def t14120 : CertTree := (.advance 9 11 t28014)
theorem t14120_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,0,2,0,5,3] [] [] t14120 = true := by
  dsimp only [t14120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28014_ok]
  decide +kernel
def t14119 : CertTree := (.advance 9 11 t28013)
theorem t14119_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,0,2,0,5,3] [] [] t14119 = true := by
  dsimp only [t14119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28013_ok]
  decide +kernel
def t14118 : CertTree := (.conflictDup 0 2 9 11)
theorem t14118_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,0,2,0,5,3] [] [] t14118 = true := by
  decide +kernel
def t14117 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14117_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,2,0,5,3] [7] [] t14117 = true := by
  decide +kernel
def t14116 : CertTree := (.dual 10001 [(417,p 0x2e992628d1883162882),(416,p 0x2278e628d14830e1882),(625,p 0x2278c628b14830e1882),(625,p 0x89e318a14840e1882)] [])
theorem t14116_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,2,7,5,3] [] [] t14116 = true := by
  decide +kernel
def t14115 : CertTree := (.advance 9 11 t28012)
theorem t14115_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,7,2,0,5,3] [] [] t14115 = true := by
  dsimp only [t14115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28012_ok]
  decide +kernel
def t14114 : CertTree := (.advance 9 11 t28011)
theorem t14114_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,0,2,0,5,3] [] [] t14114 = true := by
  dsimp only [t14114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28011_ok]
  decide +kernel
def t14113 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t14113_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,0,2,0,5,3] [] [] t14113 = true := by
  decide +kernel
def t14112 : CertTree := (.conflictDup 0 2 9 11)
theorem t14112_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,0,2,0,5,3] [] [] t14112 = true := by
  decide +kernel
def t14111 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14111_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,2,0,5,3] [7] [] t14111 = true := by
  decide +kernel
def t14110 : CertTree := (.conflictDup 7 9 9 11)
theorem t14110_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,0,2,7,6,3] [] [] t14110 = true := by
  decide +kernel
def t14109 : CertTree := (.conflictDup 6 8 9 11)
theorem t14109_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,7,2,0,6,3] [] [] t14109 = true := by
  decide +kernel
def t14108 : CertTree := (.branch false t28006 [(1,t28007),(3,t28008),(6,t28009),(8,t28010)])
theorem t14108_ok : checkTreeNode 12 85 8 [1,0,4,0,7,5,0,2,0,6,3] [] [] t14108 = true := by
  dsimp only [t14108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28006_ok,t28007_ok,t28008_ok,t28009_ok,t28010_ok]
  decide +kernel
def t14107 : CertTree := (.dual 10002 [(114,p 0xb9694172ce622414820a31a3082),(113,p 0xb96941324e622314818a3122082),(909,p 0xb96941320e61e314818a3122082),(455,p 0x1525282241cc18a5122082)] [])
theorem t14107_ok : checkTreeNode 12 85 8 [1,0,4,7,0,5,0,2,0,6,3] [] [] t14107 = true := by
  decide +kernel
def t14106 : CertTree := (.advance 0 2 t28005)
theorem t14106_ok : checkTreeNode 12 85 8 [1,7,4,0,0,5,0,2,0,6,3] [] [] t14106 = true := by
  dsimp only [t14106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28005_ok]
  decide +kernel
def t14105 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14105_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,0,2,0,6,3] [7] [] t14105 = true := by
  decide +kernel
def t14104 : CertTree := (.branch false t28000 [(1,t28001),(3,t28002),(6,t28003),(8,t28004)])
theorem t14104_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,2,0,7,3] [] [] t14104 = true := by
  dsimp only [t14104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28000_ok,t28001_ok,t28002_ok,t28003_ok,t28004_ok]
  decide +kernel
def t14103 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14103_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,2,7,0,3] [] [] t14103 = true := by
  decide +kernel
def t14102 : CertTree := (.dual 10005 [(278,p 0x175cb4a05a4e2d2612929120831e3882),(278,p 0xbae5a502d2714930f1883122082),(425,p 0xbae5250252712930910830e1882),(352,p 0xb92948910830e1882),(945,p 0x5a9410840a1082)] [])
theorem t14102_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,7,2,0,0,3] [] [] t14102 = true := by
  decide +kernel
def t14101 : CertTree := (.conflictDup 2 4 4 6)
theorem t14101_ok : checkTreeNode 12 85 8 [1,0,4,7,6,5,0,2,0,0,3] [] [] t14101 = true := by
  decide +kernel
def t14100 : CertTree := (.conflictDup 1 3 4 6)
theorem t14100_ok : checkTreeNode 12 85 8 [1,7,4,0,6,5,0,2,0,0,3] [] [] t14100 = true := by
  decide +kernel
def t14099 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t14099_ok : checkTreeNode 12 85 8 [1,0,4,0,6,5,0,2,0,0,3] [7] [] t14099 = true := by
  decide +kernel
def t14098 : CertTree := (.branch false t27994 [(3,t27995),(4,t27996),(6,t27997),(8,t27998),(9,t27999)])
theorem t14098_ok : checkTreeNode 12 85 8 [1,6,4,0,0,5,0,2,0,0,3] [] [] t14098 = true := by
  dsimp only [t14098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27994_ok,t27995_ok,t27996_ok,t27997_ok,t27998_ok,t27999_ok]
  decide +kernel
def t14097 : CertTree := (.conflictDup 7 9 9 11)
theorem t14097_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,0,2,7,6,3] [] [] t14097 = true := by
  decide +kernel
def t14096 : CertTree := (.conflictDup 6 8 9 11)
theorem t14096_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,7,2,0,6,3] [] [] t14096 = true := by
  decide +kernel
def t14095 : CertTree := (.branch false t27989 [(1,t27990),(3,t27991),(6,t27992),(8,t27993)])
theorem t14095_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,0,2,0,6,3] [] [] t14095 = true := by
  dsimp only [t14095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27989_ok,t27990_ok,t27991_ok,t27992_ok,t27993_ok]
  decide +kernel
def t14094 : CertTree := (.dual 9998 [(333,p 0xb9694174c8314398818c3162882),(667,p 0x5cb4a09a2398a18c4122082),(333,p 0x5cb4a08a2398a18c4122082),(667,p 0xf18c60a1082)] [])
theorem t14094_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,0,2,0,6,3] [] [] t14094 = true := by
  decide +kernel
def t14093 : CertTree := (.advance 0 2 t27988)
theorem t14093_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,0,2,0,6,3] [] [] t14093 = true := by
  dsimp only [t14093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27988_ok]
  decide +kernel
def t14092 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14092_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,0,2,0,6,3] [7] [] t14092 = true := by
  decide +kernel
def t14091 : CertTree := (.branch false t27983 [(1,t27984),(3,t27985),(6,t27986),(8,t27987)])
theorem t14091_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,2,0,7,3] [] [] t14091 = true := by
  dsimp only [t14091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27983_ok,t27984_ok,t27985_ok,t27986_ok,t27987_ok]
  decide +kernel
def t14090 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14090_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,2,7,0,3] [] [] t14090 = true := by
  decide +kernel
def t14089 : CertTree := (.dual 10005 [(278,p 0x175cb4a05a4e2d2612929120831e3882),(278,p 0xbae5a502d2714930f1883122082),(425,p 0xbae5250252712930910830e1882),(352,p 0xb92948910830e1882),(945,p 0x5a9410840a1082)] [])
theorem t14089_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,7,2,0,0,3] [] [] t14089 = true := by
  decide +kernel
def t14088 : CertTree := (.conflictDup 2 4 4 6)
theorem t14088_ok : checkTreeNode 12 85 8 [1,0,4,7,5,6,0,2,0,0,3] [] [] t14088 = true := by
  decide +kernel
def t14087 : CertTree := (.conflictDup 1 3 4 6)
theorem t14087_ok : checkTreeNode 12 85 8 [1,7,4,0,5,6,0,2,0,0,3] [] [] t14087 = true := by
  decide +kernel
def t14086 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t14086_ok : checkTreeNode 12 85 8 [1,0,4,0,5,6,0,2,0,0,3] [7] [] t14086 = true := by
  decide +kernel
def t6467 : CertTree := (.conflictDup 7 9 9 11)
theorem t6467_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,2,6,5,3] [] [] t6467 = true := by
  decide +kernel
def t6466 : CertTree := (.conflictDup 6 8 9 11)
theorem t6466_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,2,0,5,3] [] [] t6466 = true := by
  decide +kernel
def t6465 : CertTree := (.branch false t14117 [(1,t14118),(3,t14119),(4,t14120),(6,t14121),(8,t14122)])
theorem t6465_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,2,0,5,3] [] [] t6465 = true := by
  dsimp only [t6465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14117_ok,t14118_ok,t14119_ok,t14120_ok,t14121_ok,t14122_ok]
  decide +kernel
def t6464 : CertTree := (.branch false t14111 [(1,t14112),(3,t14113),(5,t14114),(6,t14115),(8,t14116)])
theorem t6464_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,2,0,5,3] [] [] t6464 = true := by
  dsimp only [t6464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14111_ok,t14112_ok,t14113_ok,t14114_ok,t14115_ok,t14116_ok]
  decide +kernel
def t6463 : CertTree := (.dual 9999 [(161,p 0x172d282eaa2414820a31a3082),(1089,p 0x172d282689e314814a3122082),(121,p 0x1729282289a314814a3122082),(282,p 0x44d14a50e1882)] [])
theorem t6463_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,2,0,5,3] [] [] t6463 = true := by
  decide +kernel
def t6462 : CertTree := (.dual 10002 [(1667,p 0x172d282289a58a41842082102),(3333,p 0x79a294a)] [])
theorem t6462_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,2,0,5,3] [] [] t6462 = true := by
  decide +kernel
def t6461 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6461_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,2,0,5,3] [6] [] t6461 = true := by
  decide +kernel
def t6460 : CertTree := (.branch false t14105 [(1,t14106),(3,t14107),(4,t14108),(6,t14109),(8,t14110)])
theorem t6460_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,2,0,6,3] [] [] t6460 = true := by
  dsimp only [t6460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14105_ok,t14106_ok,t14107_ok,t14108_ok,t14109_ok,t14110_ok]
  decide +kernel
def t6459 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t6459_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,2,6,0,3] [] [] t6459 = true := by
  decide +kernel
def t6458 : CertTree := (.dual 10006 [(455,p 0x2eb96940b49c5a4c4d11c831a3082),(1363,p 0xbaa4a5034910830e1882)] [])
theorem t6458_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,6,2,0,0,3] [] [] t6458 = true := by
  decide +kernel
def t6457 : CertTree := (.branch false t14099 [(1,t14100),(3,t14101),(6,t14102),(8,t14103),(9,t14104)])
theorem t6457_ok : checkTreeNode 12 85 7 [1,0,4,0,6,5,0,2,0,0,3] [] [] t6457 = true := by
  dsimp only [t6457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14099_ok,t14100_ok,t14101_ok,t14102_ok,t14103_ok,t14104_ok]
  decide +kernel
def t6456 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t6456_ok : checkTreeNode 12 85 7 [1,0,4,6,0,5,0,2,0,0,3] [] [] t6456 = true := by
  decide +kernel
def t6455 : CertTree := (.advance 0 2 t14098)
theorem t6455_ok : checkTreeNode 12 85 7 [1,6,4,0,0,5,0,2,0,0,3] [] [] t6455 = true := by
  dsimp only [t6455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14098_ok]
  decide +kernel
def t6454 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t6454_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,0,2,0,0,3] [6] [] t6454 = true := by
  decide +kernel
def t6453 : CertTree := (.branch false t14092 [(1,t14093),(3,t14094),(5,t14095),(6,t14096),(8,t14097)])
theorem t6453_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,2,0,6,3] [] [] t6453 = true := by
  dsimp only [t6453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14092_ok,t14093_ok,t14094_ok,t14095_ok,t14096_ok,t14097_ok]
  decide +kernel
def t6452 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t6452_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,2,6,0,3] [] [] t6452 = true := by
  decide +kernel
def t6451 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t6451_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,6,2,0,0,3] [] [] t6451 = true := by
  decide +kernel
def t6450 : CertTree := (.branch false t14086 [(1,t14087),(3,t14088),(6,t14089),(8,t14090),(9,t14091)])
theorem t6450_ok : checkTreeNode 12 85 7 [1,0,4,0,5,6,0,2,0,0,3] [] [] t6450 = true := by
  dsimp only [t6450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14086_ok,t14087_ok,t14088_ok,t14089_ok,t14090_ok,t14091_ok]
  decide +kernel
def t6449 : CertTree := (.dual 10002 [(531,p 0x2eb9694174c8314398818c3162882),(439,p 0x2eb969413447314398818c3162882),(151,p 0x175ca4a079a318a18c40a1082),(19,p 0x175c94a079a318a18c40a1082),(15,p 0x175494a079a318a18c40a1082),(19,p 0x5ca4a479a318a18c40a1082),(351,p 0xb94948f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t6449_ok : checkTreeNode 12 85 7 [1,0,4,6,5,0,0,2,0,0,3] [] [] t6449 = true := by
  decide +kernel
def t6448 : CertTree := (.dual 10003 [(526,p 0x2eb96941544831468c41852082902),(527,p 0x2eb96941344831468a41852082902),(1052,p 0x174c94a089a318a),(1053,p 0x5294)] [])
theorem t6448_ok : checkTreeNode 12 85 7 [1,6,4,0,5,0,0,2,0,0,3] [] [] t6448 = true := by
  decide +kernel
def t6447 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t6447_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,0,2,0,0,3] [6] [] t6447 = true := by
  decide +kernel
def t2431 : CertTree := (.branch false t6461 [(1,t6462),(3,t6463),(4,t6464),(5,t6465),(6,t6466),(8,t6467)])
theorem t2431_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,2,0,5,3] [] [] t2431 = true := by
  dsimp only [t2431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6461_ok,t6462_ok,t6463_ok,t6464_ok,t6465_ok,t6466_ok,t6467_ok]
  decide +kernel
def t2430 : CertTree := (.dual 10002 [(121,p 0x5cb5245a905d54cd1883162882),(1243,p 0x5cb5245a904d13cd1483122082),(91,p 0x172d4916a4113cd10840e1882),(212,p 0x2e529244f18a50e1882),(91,p 0x2e529244d18a50e1882)] [])
theorem t2430_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,2,5,0,3] [] [] t2430 = true := by
  decide +kernel
def t2429 : CertTree := (.dual 10003 [(462,p 0x5d72d2816939344f1883162882),(615,p 0x5d72d2814939144b1483122082),(231,p 0x2e992941134910830e1882),(38,p 0x16a50d2c910830e1882),(39,p 0x5a9434b10840e1882),(653,p 0x5a9434b10840a1082),(39,p 0x16a50d14a50a1082)] [])
theorem t2429_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,5,2,0,0,3] [] [] t2429 = true := by
  decide +kernel
def t2428 : CertTree := (.branch false t6454 [(1,t6455),(3,t6456),(4,t6457),(6,t6458),(8,t6459),(9,t6460)])
theorem t2428_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,0,2,0,0,3] [] [] t2428 = true := by
  dsimp only [t2428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6454_ok,t6455_ok,t6456_ok,t6457_ok,t6458_ok,t6459_ok,t6460_ok]
  decide +kernel
def t2427 : CertTree := (.branch false t6447 [(1,t6448),(3,t6449),(5,t6450),(6,t6451),(8,t6452),(9,t6453)])
theorem t2427_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,0,2,0,0,3] [] [] t2427 = true := by
  dsimp only [t2427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6447_ok,t6448_ok,t6449_ok,t6450_ok,t6451_ok,t6452_ok,t6453_ok]
  decide +kernel
def t2426 : CertTree := (.dual 10000 [(88,p 0x5d72d282e9a2414820a31a3082),(67,p 0x5d72d28268a2394818a3162882),(1217,p 0x5d72d282689e314814a3122082),(66,p 0x5d325282289a314814a3122082),(221,p 0x5a9444f14a50e1882)] [])
theorem t2426_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,0,2,0,0,3] [] [] t2426 = true := by
  decide +kernel
def t2425 : CertTree := (.dual 2 [(1,p 0x174c94a089a6922106)] [])
theorem t2425_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,0,2,0,0,3] [] [] t2425 = true := by
  decide +kernel
def t2424 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t2424_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,2,0,0,3] [5] [] t2424 = true := by
  decide +kernel
def t783 : CertTree := (.dual 48 [(2,p 0x172d492eba689e6962882),(1,p 0x172d492e9a279a5922082),(2,p 0x172d492e8a279a4922082),(3,p 0x172d492289e69638e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t783_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,0,2,0,3] [4] [] t783 = true := by
  decide +kernel
def t781 : CertTree := (.dual 10001 [(143,p 0x172d6a16b4972d072e99e7962882),(143,p 0x172d6a16b4972d072e79e7962882),(285,p 0x172d6a16b4972d072679e5922082),(143,p 0x172d6a16b49529071e7965922082),(429,p 0x172d6a16b49529071e79658e1882),(1714,p 0x2e5ad42d691a59238a1082)] [])
theorem t781_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,0,2,4,0] [] [] t781 = true := by
  decide +kernel
def t780 : CertTree := (.dual 48 [(2,p 0x175cb5245a902d472689e6962882),(1,p 0xbae5a922d482279a5922082),(2,p 0xbae5a922d482279a4922082),(3,p 0x5d72d491e69638e1882),(1,p 0x2e5a9434b10840a1082),(15,p 0x5ad6)] [])
theorem t780_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,4,2,0,0] [] [] t780 = true := by
  decide +kernel
def t779 : CertTree := (.dual 10002 [(6,p 0x175cb524b96838b418a9e79a3082),(177,p 0x175cb524b96838b41899e79a3082),(6,p 0x175cb524b96838b41899e6922082),(865,p 0x175cb524a92838941879e4922082),(384,p 0xbae5a924c841c79248e1882),(143,p 0x2eb96a48842079238e1882),(418,p 0x175cb52459238a1082)] [])
theorem t779_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,3,0,2,0,0] [] [] t779 = true := by
  decide +kernel
def t778 : CertTree := (.dual 10000 [(288,p 0x175cb524b96839320c51e6962882),(385,p 0x175cb524b9683931cc51e5962882),(385,p 0x175cb524992838f1cc51648e1882),(480,p 0x175cb524990838f1cc51648e1882),(193,p 0x2eb96a48f18c51638a1082),(384,p 0x17294a0a1082)] [])
theorem t778_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,3,0,2,0,0] [] [] t778 = true := by
  decide +kernel
def t777 : CertTree := (.dual 10003 [(952,p 0x175cb524b9483913c72905922082),(477,p 0x175cb52499283913c72905922082),(1428,p 0x5ca5281084)] [])
theorem t777_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,3,0,2,0,0] [] [] t777 = true := by
  decide +kernel
def t776 : CertTree := (.dual 10003 [(481,p 0x175cb524b96839344f1c83162882),(192,p 0x175cb524a94838f3cb1483122082),(289,p 0x175cb524990838f3cb14830e1882),(865,p 0x175cb524990838f34910830e1882),(96,p 0x5d72d4910840f2c910830e1882)] [])
theorem t776_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,3,0,2,0,0] [] [] t776 = true := by
  decide +kernel
def t775 : CertTree := (.dual 80 [(3,p 0x175cb524b9683933cf2c518828c2),(2,p 0x175cb524b9483933cf2c518828c2),(1,p 0x175cb524a9483933cf2c418820c2),(6,p 0x175cb524992838f3cb24318818c2),(4,p 0x5d729491e59218c6),(28,p 0x5ad6)] [])
theorem t775_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,3,0,2,0,0] [] [] t775 = true := by
  decide +kernel
def t774 : CertTree := (.dual 48 [(2,p 0x2eb96a4972d072689e6962882),(1,p 0x2eb96a49725072279a5922082),(2,p 0x2eb96a49721072279a4922082),(3,p 0x2eb96a49121071e69638e1882),(1,p 0x5cb528421034b10840a1082),(15,p 0x5ad6)] [])
theorem t774_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,3,0,2,0,0] [4] [] t774 = true := by
  decide +kernel
def t735 : CertTree := (.dual 9998 [(31,p 0xb96a48b520baeba269a3082),(32,p 0xb96a48b520ba699e6962882),(126,p 0xb96a48b520ba699a5922082),(31,p 0xb96a48b520ba689a5922082),(1069,p 0xb96a48b5209a279a5922082),(63,p 0xb96a48b5209a269a38e1882),(157,p 0xb96a48b52099a69638e1882),(63,p 0xb96a48b52099a69638a1082),(535,p 0xd14a50a1082)] [])
theorem t735_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,0,2,4,0,3] [] [] t735 = true := by
  decide +kernel
def t734 : CertTree := (.dual 9999 [(764,p 0xbae5a502d272689e5962882),(262,p 0xbae5a502d27228965922082),(197,p 0x2d4a2259238e1882),(480,p 0x2d4a1e59238a1082),(109,p 0xb52859238a1082),(109,p 0xb52838a1082)] [])
theorem t734_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,4,2,0,0,3] [] [] t734 = true := by
  decide +kernel
def t730 : CertTree := (.branch false t2424 [(1,t2425),(3,t2426),(4,t2427),(5,t2428),(6,t2429),(8,t2430),(9,t2431)])
theorem t730_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,0,2,0,0,3] [] [] t730 = true := by
  dsimp only [t730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2424_ok,t2425_ok,t2426_ok,t2427_ok,t2428_ok,t2429_ok,t2430_ok,t2431_ok]
  decide +kernel
end Pure12L85
