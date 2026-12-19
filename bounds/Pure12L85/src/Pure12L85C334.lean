import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211182 : CertTree := (.conflictDup 2 5 7 11)
theorem t211182_ok : checkTreeNode 12 85 19 [1,8,4,18,6,16,3,11,10,5,2] [] [] t211182 = true := by
  decide +kernel
def t211181 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211181_ok : checkTreeNode 12 85 19 [1,8,4,0,6,16,3,11,10,5,2] [18] [] t211181 = true := by
  decide +kernel
def t211047 : CertTree := (.branch false t211181 [(3,t211182)])
theorem t211047_ok : checkTreeNode 12 85 18 [1,8,4,0,6,16,3,11,10,5,2] [] [] t211047 = true := by
  dsimp only [t211047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211181_ok,t211182_ok]
  decide +kernel
def t210648 : CertTree := (.conflictDup 5 8 8 11)
theorem t210648_ok : checkTreeNode 12 85 17 [1,9,4,0,6,12,3,8,16,5,2] [] [] t210648 = true := by
  decide +kernel
def t210647 : CertTree := (.conflictDup 1 4 4 8)
theorem t210647_ok : checkTreeNode 12 85 17 [1,9,4,16,6,12,3,8,0,5,2] [] [] t210647 = true := by
  decide +kernel
def t210646 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210646_ok : checkTreeNode 12 85 17 [1,9,4,0,6,12,3,8,0,5,2] [16] [] t210646 = true := by
  decide +kernel
def t210645 : CertTree := (.advance 8 11 t211047)
theorem t210645_ok : checkTreeNode 12 85 17 [1,8,4,0,6,16,3,11,10,5,2] [] [] t210645 = true := by
  dsimp only [t210645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211047_ok]
  decide +kernel
def t210644 : CertTree := (.conflictDup 1 4 7 11)
theorem t210644_ok : checkTreeNode 12 85 17 [1,8,4,16,6,0,3,11,10,5,2] [] [] t210644 = true := by
  decide +kernel
def t210643 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t210643_ok : checkTreeNode 12 85 17 [1,8,4,0,6,0,3,11,10,5,2] [16] [] t210643 = true := by
  decide +kernel
def t209502 : CertTree := (.branch false t210646 [(3,t210647),(8,t210648)])
theorem t209502_ok : checkTreeNode 12 85 16 [1,9,4,0,6,12,3,8,0,5,2] [] [] t209502 = true := by
  dsimp only [t209502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210646_ok,t210647_ok,t210648_ok]
  decide +kernel
def t209501 : CertTree := (.conflictDup 2 5 8 11)
theorem t209501_ok : checkTreeNode 12 85 16 [1,9,4,12,6,0,3,8,15,5,2] [] [] t209501 = true := by
  decide +kernel
def t209500 : CertTree := (.conflictDup 0 4 5 8)
theorem t209500_ok : checkTreeNode 12 85 16 [1,9,4,12,6,15,3,8,0,5,2] [] [] t209500 = true := by
  decide +kernel
def t209499 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209499_ok : checkTreeNode 12 85 16 [1,9,4,12,6,0,3,8,0,5,2] [15] [] t209499 = true := by
  decide +kernel
def t209498 : CertTree := (.branch false t210643 [(3,t210644),(5,t210645)])
theorem t209498_ok : checkTreeNode 12 85 16 [1,8,4,0,6,0,3,11,10,5,2] [] [] t209498 = true := by
  dsimp only [t209498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210643_ok,t210644_ok,t210645_ok]
  decide +kernel
def t209497 : CertTree := (.conflictDup 5 8 8 10)
theorem t209497_ok : checkTreeNode 12 85 16 [1,13,4,6,0,9,3,8,15,5,2] [] [] t209497 = true := by
  decide +kernel
def t209496 : CertTree := (.conflictDup 0 4 4 6)
theorem t209496_ok : checkTreeNode 12 85 16 [1,13,4,6,15,9,3,8,0,5,2] [] [] t209496 = true := by
  decide +kernel
def t209495 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209495_ok : checkTreeNode 12 85 16 [1,13,4,6,0,9,3,8,0,5,2] [15] [] t209495 = true := by
  decide +kernel
def t209494 : CertTree := (.conflictDup 5 8 8 10)
theorem t209494_ok : checkTreeNode 12 85 16 [1,13,4,6,0,8,3,9,15,5,2] [] [] t209494 = true := by
  decide +kernel
def t209493 : CertTree := (.conflictDup 1 4 4 6)
theorem t209493_ok : checkTreeNode 12 85 16 [1,13,4,6,15,8,3,9,0,5,2] [] [] t209493 = true := by
  decide +kernel
def t209492 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209492_ok : checkTreeNode 12 85 16 [1,13,4,6,0,8,3,9,0,5,2] [15] [] t209492 = true := by
  decide +kernel
def t205707 : CertTree := (.conflictDup 4 7 8 11)
theorem t205707_ok : checkTreeNode 12 85 15 [1,11,4,0,8,10,3,6,14,5,2] [] [] t205707 = true := by
  decide +kernel
def t205706 : CertTree := (.conflictDup 2 4 4 6)
theorem t205706_ok : checkTreeNode 12 85 15 [1,11,4,14,8,10,3,6,0,5,2] [] [] t205706 = true := by
  decide +kernel
def t205705 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205705_ok : checkTreeNode 12 85 15 [1,11,4,0,8,10,3,6,0,5,2] [14] [] t205705 = true := by
  decide +kernel
def t205704 : CertTree := (.advance 5 7 t209502)
theorem t205704_ok : checkTreeNode 12 85 15 [1,9,4,0,6,12,3,8,0,5,2] [] [] t205704 = true := by
  dsimp only [t205704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209502_ok]
  decide +kernel
def t205703 : CertTree := (.branch false t209499 [(5,t209500),(8,t209501)])
theorem t205703_ok : checkTreeNode 12 85 15 [1,9,4,12,6,0,3,8,0,5,2] [] [] t205703 = true := by
  dsimp only [t205703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209499_ok,t209500_ok,t209501_ok]
  decide +kernel
def t205702 : CertTree := (.advance 8 10 t209498)
theorem t205702_ok : checkTreeNode 12 85 15 [1,8,4,0,6,0,3,11,10,5,2] [] [] t205702 = true := by
  dsimp only [t205702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209498_ok]
  decide +kernel
def t205701 : CertTree := (.branch false t209495 [(4,t209496),(8,t209497)])
theorem t205701_ok : checkTreeNode 12 85 15 [1,13,4,6,0,9,3,8,0,5,2] [] [] t205701 = true := by
  dsimp only [t205701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209495_ok,t209496_ok,t209497_ok]
  decide +kernel
def t205700 : CertTree := (.branch false t209492 [(4,t209493),(8,t209494)])
theorem t205700_ok : checkTreeNode 12 85 15 [1,13,4,6,0,8,3,9,0,5,2] [] [] t205700 = true := by
  dsimp only [t205700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209492_ok,t209493_ok,t209494_ok]
  decide +kernel
def t195683 : CertTree := (.branch false t205705 [(3,t205706),(8,t205707)])
theorem t195683_ok : checkTreeNode 12 85 14 [1,11,4,0,8,10,3,6,0,5,2] [] [] t195683 = true := by
  dsimp only [t195683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205705_ok,t205706_ok,t205707_ok]
  decide +kernel
def t195682 : CertTree := (.conflictDup 3 5 8 11)
theorem t195682_ok : checkTreeNode 12 85 14 [1,10,4,12,8,0,3,6,13,5,2] [] [] t195682 = true := by
  decide +kernel
def t195681 : CertTree := (.conflictDup 2 4 5 7)
theorem t195681_ok : checkTreeNode 12 85 14 [1,10,4,12,8,13,3,6,0,5,2] [] [] t195681 = true := by
  decide +kernel
def t195680 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195680_ok : checkTreeNode 12 85 14 [1,10,4,12,8,0,3,6,0,5,2] [13] [] t195680 = true := by
  decide +kernel
def t195679 : CertTree := (.advance 0 3 t205704)
theorem t195679_ok : checkTreeNode 12 85 14 [1,9,4,0,6,12,3,8,0,5,2] [] [] t195679 = true := by
  dsimp only [t195679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205704_ok]
  decide +kernel
def t195678 : CertTree := (.advance 0 3 t205703)
theorem t195678_ok : checkTreeNode 12 85 14 [1,9,4,12,6,0,3,8,0,5,2] [] [] t195678 = true := by
  dsimp only [t195678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205703_ok]
  decide +kernel
def t195677 : CertTree := (.advance 6 8 t205702)
theorem t195677_ok : checkTreeNode 12 85 14 [1,8,4,0,6,0,3,11,10,5,2] [] [] t195677 = true := by
  dsimp only [t195677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205702_ok]
  decide +kernel
def t195676 : CertTree := (.conflictDup 5 8 8 11)
theorem t195676_ok : checkTreeNode 12 85 14 [1,0,4,6,0,9,3,8,13,5,2] [] [] t195676 = true := by
  decide +kernel
def t195675 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t195675_ok : checkTreeNode 12 85 14 [1,0,4,6,13,9,3,8,0,5,2] [] [] t195675 = true := by
  decide +kernel
def t195674 : CertTree := (.advance 0 2 t205701)
theorem t195674_ok : checkTreeNode 12 85 14 [1,13,4,6,0,9,3,8,0,5,2] [] [] t195674 = true := by
  dsimp only [t195674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205701_ok]
  decide +kernel
def t195673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195673_ok : checkTreeNode 12 85 14 [1,0,4,6,0,9,3,8,0,5,2] [13] [] t195673 = true := by
  decide +kernel
def t195672 : CertTree := (.conflictDup 5 8 8 11)
theorem t195672_ok : checkTreeNode 12 85 14 [1,0,4,6,0,8,3,9,13,5,2] [] [] t195672 = true := by
  decide +kernel
def t195671 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t195671_ok : checkTreeNode 12 85 14 [1,0,4,6,13,8,3,9,0,5,2] [] [] t195671 = true := by
  decide +kernel
def t195670 : CertTree := (.advance 0 2 t205700)
theorem t195670_ok : checkTreeNode 12 85 14 [1,13,4,6,0,8,3,9,0,5,2] [] [] t195670 = true := by
  dsimp only [t195670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205700_ok]
  decide +kernel
def t195669 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195669_ok : checkTreeNode 12 85 14 [1,0,4,6,0,8,3,9,0,5,2] [13] [] t195669 = true := by
  decide +kernel
def t175076 : CertTree := (.advance 5 7 t195683)
theorem t175076_ok : checkTreeNode 12 85 13 [1,11,4,0,8,10,3,6,0,5,2] [] [] t175076 = true := by
  dsimp only [t175076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195683_ok]
  decide +kernel
def t175075 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t175075_ok : checkTreeNode 12 85 13 [1,10,4,0,8,0,3,6,12,5,2] [] [] t175075 = true := by
  decide +kernel
def t175074 : CertTree := (.conflictDup 0 3 5 7)
theorem t175074_ok : checkTreeNode 12 85 13 [1,10,4,0,8,12,3,6,0,5,2] [] [] t175074 = true := by
  decide +kernel
def t175073 : CertTree := (.branch false t195680 [(5,t195681),(8,t195682)])
theorem t175073_ok : checkTreeNode 12 85 13 [1,10,4,12,8,0,3,6,0,5,2] [] [] t175073 = true := by
  dsimp only [t175073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195680_ok,t195681_ok,t195682_ok]
  decide +kernel
def t175072 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175072_ok : checkTreeNode 12 85 13 [1,10,4,0,8,0,3,6,0,5,2] [12] [] t175072 = true := by
  decide +kernel
def t175071 : CertTree := (.conflictDup 6 8 8 11)
theorem t175071_ok : checkTreeNode 12 85 13 [1,0,4,10,11,6,3,12,8,5,2] [] [] t175071 = true := by
  decide +kernel
def t175070 : CertTree := (.conflictDup 0 2 8 10)
theorem t175070_ok : checkTreeNode 12 85 13 [1,12,4,10,11,6,3,0,8,5,2] [] [] t175070 = true := by
  decide +kernel
def t175069 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t175069_ok : checkTreeNode 12 85 13 [1,0,4,10,11,6,3,0,8,5,2] [12] [] t175069 = true := by
  decide +kernel
def t175068 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t175068_ok : checkTreeNode 12 85 13 [1,9,4,0,6,0,3,8,12,5,2] [] [] t175068 = true := by
  decide +kernel
def t175067 : CertTree := (.advance 1 3 t195679)
theorem t175067_ok : checkTreeNode 12 85 13 [1,9,4,0,6,12,3,8,0,5,2] [] [] t175067 = true := by
  dsimp only [t175067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195679_ok]
  decide +kernel
def t175066 : CertTree := (.advance 1 3 t195678)
theorem t175066_ok : checkTreeNode 12 85 13 [1,9,4,12,6,0,3,8,0,5,2] [] [] t175066 = true := by
  dsimp only [t175066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195678_ok]
  decide +kernel
def t175065 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175065_ok : checkTreeNode 12 85 13 [1,9,4,0,6,0,3,8,0,5,2] [12] [] t175065 = true := by
  decide +kernel
def t175064 : CertTree := (.advance 0 3 t195677)
theorem t175064_ok : checkTreeNode 12 85 13 [1,8,4,0,6,0,3,11,10,5,2] [] [] t175064 = true := by
  dsimp only [t175064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195677_ok]
  decide +kernel
def t175063 : CertTree := (.branch false t195673 [(1,t195674),(4,t195675),(8,t195676)])
theorem t175063_ok : checkTreeNode 12 85 13 [1,0,4,6,0,9,3,8,0,5,2] [] [] t175063 = true := by
  dsimp only [t175063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195673_ok,t195674_ok,t195675_ok,t195676_ok]
  decide +kernel
def t175062 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t175062_ok : checkTreeNode 12 85 13 [1,0,4,6,0,8,3,12,9,5,2] [] [] t175062 = true := by
  decide +kernel
def t175061 : CertTree := (.dual 10001 [(60,p 0x2e4a0e2106162882),(1145,p 0x2e4a0e2106122082),(60,p 0x2a4a0e2106122082),(181,p 0x26420e2106122082),(120,p 0x112107122082),(121,p 0x1121070e1882)] [])
theorem t175061_ok : checkTreeNode 12 85 13 [1,0,4,6,12,8,3,0,9,5,2] [] [] t175061 = true := by
  decide +kernel
def t175060 : CertTree := (.conflictDup 1 3 8 11)
theorem t175060_ok : checkTreeNode 12 85 13 [1,12,4,6,0,8,3,0,9,5,2] [] [] t175060 = true := by
  decide +kernel
def t175059 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t175059_ok : checkTreeNode 12 85 13 [1,0,4,6,0,8,3,0,9,5,2] [12] [] t175059 = true := by
  decide +kernel
def t175058 : CertTree := (.branch false t195669 [(1,t195670),(4,t195671),(8,t195672)])
theorem t175058_ok : checkTreeNode 12 85 13 [1,0,4,6,0,8,3,9,0,5,2] [] [] t175058 = true := by
  dsimp only [t175058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195669_ok,t195670_ok,t195671_ok,t195672_ok]
  decide +kernel
def t141367 : CertTree := (.conflictDup 4 6 8 11)
theorem t141367_ok : checkTreeNode 12 85 12 [1,0,4,0,8,10,3,6,11,5,2] [] [] t141367 = true := by
  decide +kernel
def t141366 : CertTree := (.conflictDup 3 5 5 8)
theorem t141366_ok : checkTreeNode 12 85 12 [1,0,4,11,8,10,3,6,0,5,2] [] [] t141366 = true := by
  decide +kernel
def t141365 : CertTree := (.advance 0 2 t175076)
theorem t141365_ok : checkTreeNode 12 85 12 [1,11,4,0,8,10,3,6,0,5,2] [] [] t141365 = true := by
  dsimp only [t141365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175076_ok]
  decide +kernel
def t141364 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t141364_ok : checkTreeNode 12 85 12 [1,0,4,0,8,10,3,6,0,5,2] [11] [] t141364 = true := by
  decide +kernel
def t141363 : CertTree := (.branch false t175072 [(3,t175073),(5,t175074),(8,t175075)])
theorem t141363_ok : checkTreeNode 12 85 12 [1,10,4,0,8,0,3,6,0,5,2] [] [] t141363 = true := by
  dsimp only [t141363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175072_ok,t175073_ok,t175074_ok,t175075_ok]
  decide +kernel
def t141362 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141362_ok : checkTreeNode 12 85 12 [1,0,4,8,0,10,3,6,11,5,2] [] [] t141362 = true := by
  decide +kernel
def t141361 : CertTree := (.conflictDup 3 5 5 8)
theorem t141361_ok : checkTreeNode 12 85 12 [1,0,4,8,11,10,3,6,0,5,2] [] [] t141361 = true := by
  decide +kernel
def t141360 : CertTree := (.conflictDup 0 2 2 4)
theorem t141360_ok : checkTreeNode 12 85 12 [1,11,4,8,0,10,3,6,0,5,2] [] [] t141360 = true := by
  decide +kernel
def t141359 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141359_ok : checkTreeNode 12 85 12 [1,0,4,8,0,10,3,6,0,5,2] [11] [] t141359 = true := by
  decide +kernel
def t141358 : CertTree := (.conflictDup 4 7 7 9)
theorem t141358_ok : checkTreeNode 12 85 12 [1,0,4,0,10,6,3,11,8,5,2] [] [] t141358 = true := by
  decide +kernel
def t141357 : CertTree := (.conflictDup 2 4 8 11)
theorem t141357_ok : checkTreeNode 12 85 12 [1,0,4,11,10,6,3,0,8,5,2] [] [] t141357 = true := by
  decide +kernel
def t141356 : CertTree := (.conflictDup 1 3 8 11)
theorem t141356_ok : checkTreeNode 12 85 12 [1,11,4,0,10,6,3,0,8,5,2] [] [] t141356 = true := by
  decide +kernel
def t141355 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t141355_ok : checkTreeNode 12 85 12 [1,0,4,0,10,6,3,0,8,5,2] [11] [] t141355 = true := by
  decide +kernel
def t141354 : CertTree := (.conflictDup 2 4 6 8)
theorem t141354_ok : checkTreeNode 12 85 12 [1,0,4,10,0,6,3,11,8,5,2] [] [] t141354 = true := by
  decide +kernel
def t141353 : CertTree := (.branch false t175069 [(1,t175070),(7,t175071)])
theorem t141353_ok : checkTreeNode 12 85 12 [1,0,4,10,11,6,3,0,8,5,2] [] [] t141353 = true := by
  dsimp only [t141353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175069_ok,t175070_ok,t175071_ok]
  decide +kernel
def t141352 : CertTree := (.conflictDup 1 3 8 11)
theorem t141352_ok : checkTreeNode 12 85 12 [1,11,4,10,0,6,3,0,8,5,2] [] [] t141352 = true := by
  decide +kernel
def t141351 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141351_ok : checkTreeNode 12 85 12 [1,0,4,10,0,6,3,0,8,5,2] [11] [] t141351 = true := by
  decide +kernel
def t141350 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141350_ok : checkTreeNode 12 85 12 [1,0,4,8,0,6,3,11,10,5,2] [] [] t141350 = true := by
  decide +kernel
def t141349 : CertTree := (.conflictDup 4 6 8 11)
theorem t141349_ok : checkTreeNode 12 85 12 [1,0,4,8,11,6,3,0,10,5,2] [] [] t141349 = true := by
  decide +kernel
def t141348 : CertTree := (.conflictDup 1 3 8 10)
theorem t141348_ok : checkTreeNode 12 85 12 [1,11,4,8,0,6,3,0,10,5,2] [] [] t141348 = true := by
  decide +kernel
def t141347 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141347_ok : checkTreeNode 12 85 12 [1,0,4,8,0,6,3,0,10,5,2] [11] [] t141347 = true := by
  decide +kernel
def t141346 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141346_ok : checkTreeNode 12 85 12 [1,0,4,8,0,6,3,10,11,5,2] [] [] t141346 = true := by
  decide +kernel
def t141345 : CertTree := (.conflictDup 3 5 5 8)
theorem t141345_ok : checkTreeNode 12 85 12 [1,0,4,8,11,6,3,10,0,5,2] [] [] t141345 = true := by
  decide +kernel
def t141344 : CertTree := (.conflictDup 0 2 2 4)
theorem t141344_ok : checkTreeNode 12 85 12 [1,11,4,8,0,6,3,10,0,5,2] [] [] t141344 = true := by
  decide +kernel
def t141343 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141343_ok : checkTreeNode 12 85 12 [1,0,4,8,0,6,3,10,0,5,2] [11] [] t141343 = true := by
  decide +kernel
def t141342 : CertTree := (.branch false t175065 [(3,t175066),(5,t175067),(8,t175068)])
theorem t141342_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,3,8,0,5,2] [] [] t141342 = true := by
  dsimp only [t141342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175065_ok,t175066_ok,t175067_ok,t175068_ok]
  decide +kernel
def t141341 : CertTree := (.advance 1 3 t175064)
theorem t141341_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,3,11,10,5,2] [] [] t141341 = true := by
  dsimp only [t141341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175064_ok]
  decide +kernel
def t141340 : CertTree := (.conflictDup 4 6 8 11)
theorem t141340_ok : checkTreeNode 12 85 12 [1,8,4,0,6,11,3,0,10,5,2] [] [] t141340 = true := by
  decide +kernel
def t141339 : CertTree := (.conflictDup 3 5 8 11)
theorem t141339_ok : checkTreeNode 12 85 12 [1,8,4,11,6,0,3,0,10,5,2] [] [] t141339 = true := by
  decide +kernel
def t141338 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141338_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,3,0,10,5,2] [11] [] t141338 = true := by
  decide +kernel
def t141337 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141337_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,3,11,8,5,2] [] [] t141337 = true := by
  decide +kernel
def t141336 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t141336_ok : checkTreeNode 12 85 12 [1,0,4,6,11,9,3,0,8,5,2] [] [] t141336 = true := by
  decide +kernel
def t141335 : CertTree := (.conflictDup 1 3 8 11)
theorem t141335_ok : checkTreeNode 12 85 12 [1,11,4,6,0,9,3,0,8,5,2] [] [] t141335 = true := by
  decide +kernel
def t141334 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141334_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,3,0,8,5,2] [11] [] t141334 = true := by
  decide +kernel
def t141333 : CertTree := (.advance 5 7 t175063)
theorem t141333_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,3,8,0,5,2] [] [] t141333 = true := by
  dsimp only [t141333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175063_ok]
  decide +kernel
def t141332 : CertTree := (.branch false t175059 [(1,t175060),(4,t175061),(7,t175062)])
theorem t141332_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,3,0,9,5,2] [] [] t141332 = true := by
  dsimp only [t141332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175059_ok,t175060_ok,t175061_ok,t175062_ok]
  decide +kernel
def t141331 : CertTree := (.advance 6 8 t175058)
theorem t141331_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,3,9,0,5,2] [] [] t141331 = true := by
  dsimp only [t141331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175058_ok]
  decide +kernel
def t102383 : CertTree := (.conflictDup 6 8 8 11)
theorem t102383_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,3,10,6,5,2] [] [] t102383 = true := by
  decide +kernel
def t102382 : CertTree := (.dual 10000 [(547,p 0x5cb41c4a0c2105162882),(117,p 0x5cb41c420c2105162882),(78,p 0x2e5a0e2106122082),(1055,p 0x1121070e1882)] [])
theorem t102382_ok : checkTreeNode 12 85 11 [1,0,4,10,8,9,3,0,6,5,2] [] [] t102382 = true := by
  decide +kernel
def t102381 : CertTree := (.conflictDup 0 2 8 10)
theorem t102381_ok : checkTreeNode 12 85 11 [1,10,4,0,8,9,3,0,6,5,2] [] [] t102381 = true := by
  decide +kernel
def t102380 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t102380_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,3,0,6,5,2] [10] [] t102380 = true := by
  decide +kernel
def t102379 : CertTree := (.conflictDup 5 8 8 11)
theorem t102379_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,3,6,10,5,2] [] [] t102379 = true := by
  decide +kernel
def t102378 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t102378_ok : checkTreeNode 12 85 11 [1,0,4,0,10,8,3,6,0,5,2] [] [] t102378 = true := by
  decide +kernel
def t102377 : CertTree := (.dual 10003 [(366,p 0x5cb4a05a4e2d2622414820a3162882),(366,p 0x5cb4a05a4e2d262239481ca3122082),(1219,p 0x4a5214a50e1882)] [])
theorem t102377_ok : checkTreeNode 12 85 11 [1,0,4,10,0,8,3,6,0,5,2] [] [] t102377 = true := by
  decide +kernel
def t102376 : CertTree := (.conflictDup 0 2 5 7)
theorem t102376_ok : checkTreeNode 12 85 11 [1,10,4,0,0,8,3,6,0,5,2] [] [] t102376 = true := by
  decide +kernel
def t102375 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t102375_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,3,6,0,5,2] [10] [] t102375 = true := by
  decide +kernel
def t102374 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102374_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,3,6,10,5,2] [] [] t102374 = true := by
  decide +kernel
def t102373 : CertTree := (.branch false t141364 [(1,t141365),(3,t141366),(8,t141367)])
theorem t102373_ok : checkTreeNode 12 85 11 [1,0,4,0,8,10,3,6,0,5,2] [] [] t102373 = true := by
  dsimp only [t102373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141364_ok,t141365_ok,t141366_ok,t141367_ok]
  decide +kernel
def t102372 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t102372_ok : checkTreeNode 12 85 11 [1,0,4,10,8,0,3,6,0,5,2] [] [] t102372 = true := by
  decide +kernel
def t102371 : CertTree := (.advance 0 2 t141363)
theorem t102371_ok : checkTreeNode 12 85 11 [1,10,4,0,8,0,3,6,0,5,2] [] [] t102371 = true := by
  dsimp only [t102371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141363_ok]
  decide +kernel
def t102370 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102370_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,3,6,0,5,2] [10] [] t102370 = true := by
  decide +kernel
def t102369 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t102369_ok : checkTreeNode 12 85 11 [1,0,4,8,0,0,3,6,10,5,2] [] [] t102369 = true := by
  decide +kernel
def t102368 : CertTree := (.branch false t141359 [(1,t141360),(4,t141361),(8,t141362)])
theorem t102368_ok : checkTreeNode 12 85 11 [1,0,4,8,0,10,3,6,0,5,2] [] [] t102368 = true := by
  dsimp only [t102368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141359_ok,t141360_ok,t141361_ok,t141362_ok]
  decide +kernel
def t102367 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t102367_ok : checkTreeNode 12 85 11 [1,0,4,8,10,0,3,6,0,5,2] [] [] t102367 = true := by
  decide +kernel
def t102366 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t102366_ok : checkTreeNode 12 85 11 [1,10,4,8,0,0,3,6,0,5,2] [] [] t102366 = true := by
  decide +kernel
def t102365 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t102365_ok : checkTreeNode 12 85 11 [1,0,4,8,0,0,3,6,0,5,2] [10] [] t102365 = true := by
  decide +kernel
def t102364 : CertTree := (.conflictDup 6 8 8 10)
theorem t102364_ok : checkTreeNode 12 85 11 [1,0,4,0,0,6,3,10,8,5,2] [] [] t102364 = true := by
  decide +kernel
def t102363 : CertTree := (.branch false t141355 [(1,t141356),(3,t141357),(7,t141358)])
theorem t102363_ok : checkTreeNode 12 85 11 [1,0,4,0,10,6,3,0,8,5,2] [] [] t102363 = true := by
  dsimp only [t102363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141355_ok,t141356_ok,t141357_ok,t141358_ok]
  decide +kernel
def t102362 : CertTree := (.branch false t141351 [(1,t141352),(4,t141353),(7,t141354)])
theorem t102362_ok : checkTreeNode 12 85 11 [1,0,4,10,0,6,3,0,8,5,2] [] [] t102362 = true := by
  dsimp only [t102362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141351_ok,t141352_ok,t141353_ok,t141354_ok]
  decide +kernel
def t102361 : CertTree := (.conflictDup 0 3 8 11)
theorem t102361_ok : checkTreeNode 12 85 11 [1,10,4,0,0,6,3,0,8,5,2] [] [] t102361 = true := by
  decide +kernel
def t102360 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t102360_ok : checkTreeNode 12 85 11 [1,0,4,0,0,6,3,0,8,5,2] [10] [] t102360 = true := by
  decide +kernel
def t102359 : CertTree := (.conflictDup 5 8 8 11)
theorem t102359_ok : checkTreeNode 12 85 11 [1,0,4,0,0,6,3,8,10,5,2] [] [] t102359 = true := by
  decide +kernel
def t102358 : CertTree := (.dual 10003 [(357,p 0x5cb4a05a4e2d2614929120831a3082),(179,p 0x5cb4a05a4e2d2612928f1883122082),(1339,p 0x14948910830e1882)] [])
theorem t102358_ok : checkTreeNode 12 85 11 [1,0,4,0,10,6,3,8,0,5,2] [] [] t102358 = true := by
  decide +kernel
def t102357 : CertTree := (.dual 10003 [(366,p 0x5cb4a05a4e2d2622414820a3162882),(366,p 0x5cb4a05a4e2d262239481ca3122082),(1219,p 0x4a5214a50e1882)] [])
theorem t102357_ok : checkTreeNode 12 85 11 [1,0,4,10,0,6,3,8,0,5,2] [] [] t102357 = true := by
  decide +kernel
def t102356 : CertTree := (.conflictDup 0 2 6 8)
theorem t102356_ok : checkTreeNode 12 85 11 [1,10,4,0,0,6,3,8,0,5,2] [] [] t102356 = true := by
  decide +kernel
def t102355 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t102355_ok : checkTreeNode 12 85 11 [1,0,4,0,0,6,3,8,0,5,2] [10] [] t102355 = true := by
  decide +kernel
def t102354 : CertTree := (.conflictDup 4 7 8 11)
theorem t102354_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,3,0,10,5,2] [] [] t102354 = true := by
  decide +kernel
def t102353 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e2d261692911c831a3082),(1667,p 0x16948b10830e1882)] [])
theorem t102353_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,3,10,0,5,2] [] [] t102353 = true := by
  decide +kernel
def t102352 : CertTree := (.conflictDup 2 4 4 6)
theorem t102352_ok : checkTreeNode 12 85 11 [1,0,4,10,8,6,3,0,0,5,2] [] [] t102352 = true := by
  decide +kernel
def t102351 : CertTree := (.conflictDup 1 3 4 6)
theorem t102351_ok : checkTreeNode 12 85 11 [1,10,4,0,8,6,3,0,0,5,2] [] [] t102351 = true := by
  decide +kernel
def t102350 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t102350_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,3,0,0,5,2] [10] [] t102350 = true := by
  decide +kernel
def t102349 : CertTree := (.branch false t141347 [(1,t141348),(4,t141349),(7,t141350)])
theorem t102349_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,3,0,10,5,2] [] [] t102349 = true := by
  dsimp only [t102349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141347_ok,t141348_ok,t141349_ok,t141350_ok]
  decide +kernel
def t102348 : CertTree := (.branch false t141343 [(1,t141344),(4,t141345),(8,t141346)])
theorem t102348_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,3,10,0,5,2] [] [] t102348 = true := by
  dsimp only [t102348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141343_ok,t141344_ok,t141345_ok,t141346_ok]
  decide +kernel
def t102347 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t102347_ok : checkTreeNode 12 85 11 [1,0,4,8,10,6,3,0,0,5,2] [] [] t102347 = true := by
  decide +kernel
def t102346 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t102346_ok : checkTreeNode 12 85 11 [1,10,4,8,0,6,3,0,0,5,2] [] [] t102346 = true := by
  decide +kernel
def t102345 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t102345_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,3,0,0,5,2] [10] [] t102345 = true := by
  decide +kernel
def t102344 : CertTree := (.conflictDup 4 6 8 10)
theorem t102344_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,3,8,10,5,2] [] [] t102344 = true := by
  decide +kernel
def t102343 : CertTree := (.conflictDup 2 5 5 8)
theorem t102343_ok : checkTreeNode 12 85 11 [1,0,4,10,6,9,3,8,0,5,2] [] [] t102343 = true := by
  decide +kernel
def t102342 : CertTree := (.conflictDup 0 2 6 8)
theorem t102342_ok : checkTreeNode 12 85 11 [1,10,4,0,6,9,3,8,0,5,2] [] [] t102342 = true := by
  decide +kernel
def t102341 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t102341_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,3,8,0,5,2] [10] [] t102341 = true := by
  decide +kernel
def t102340 : CertTree := (.advance 6 8 t141342)
theorem t102340_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,3,8,0,5,2] [] [] t102340 = true := by
  dsimp only [t102340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141342_ok]
  decide +kernel
def t102339 : CertTree := (.conflictDup 4 7 8 11)
theorem t102339_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,3,9,10,5,2] [] [] t102339 = true := by
  decide +kernel
def t102338 : CertTree := (.conflictDup 2 5 5 8)
theorem t102338_ok : checkTreeNode 12 85 11 [1,0,4,10,6,8,3,9,0,5,2] [] [] t102338 = true := by
  decide +kernel
def t102337 : CertTree := (.conflictDup 0 2 5 7)
theorem t102337_ok : checkTreeNode 12 85 11 [1,10,4,0,6,8,3,9,0,5,2] [] [] t102337 = true := by
  decide +kernel
def t102336 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t102336_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,3,9,0,5,2] [10] [] t102336 = true := by
  decide +kernel
def t102335 : CertTree := (.branch false t141338 [(3,t141339),(5,t141340),(7,t141341)])
theorem t102335_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,3,0,10,5,2] [] [] t102335 = true := by
  dsimp only [t102335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141338_ok,t141339_ok,t141340_ok,t141341_ok]
  decide +kernel
def t102334 : CertTree := (.conflictDup 0 3 6 8)
theorem t102334_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,3,10,0,5,2] [] [] t102334 = true := by
  decide +kernel
def t102333 : CertTree := (.conflictDup 0 3 5 7)
theorem t102333_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,3,0,0,5,2] [] [] t102333 = true := by
  decide +kernel
def t102332 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t102332_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,3,0,0,5,2] [] [] t102332 = true := by
  decide +kernel
def t102331 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102331_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,3,0,0,5,2] [10] [] t102331 = true := by
  decide +kernel
def t102330 : CertTree := (.branch false t141334 [(1,t141335),(4,t141336),(7,t141337)])
theorem t102330_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,3,0,8,5,2] [] [] t102330 = true := by
  dsimp only [t102330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141334_ok,t141335_ok,t141336_ok,t141337_ok]
  decide +kernel
def t102329 : CertTree := (.advance 6 8 t141333)
theorem t102329_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,3,8,0,5,2] [] [] t102329 = true := by
  dsimp only [t102329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141333_ok]
  decide +kernel
def t102328 : CertTree := (.advance 5 7 t141332)
theorem t102328_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,3,0,9,5,2] [] [] t102328 = true := by
  dsimp only [t102328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141332_ok]
  decide +kernel
def t102327 : CertTree := (.advance 5 7 t141331)
theorem t102327_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,3,9,0,5,2] [] [] t102327 = true := by
  dsimp only [t102327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141331_ok]
  decide +kernel
def t64350 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64350_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,3,9,6,5,2] [] [] t64350 = true := by
  decide +kernel
def t64349 : CertTree := (.branch false t102380 [(1,t102381),(3,t102382),(7,t102383)])
theorem t64349_ok : checkTreeNode 12 85 10 [1,0,4,0,8,9,3,0,6,5,2] [] [] t64349 = true := by
  dsimp only [t64349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102380_ok,t102381_ok,t102382_ok,t102383_ok]
  decide +kernel
def t64348 : CertTree := (.conflictDup 2 4 8 11)
theorem t64348_ok : checkTreeNode 12 85 10 [1,0,4,9,8,0,3,0,6,5,2] [] [] t64348 = true := by
  decide +kernel
def t64347 : CertTree := (.conflictDup 1 3 8 11)
theorem t64347_ok : checkTreeNode 12 85 10 [1,9,4,0,8,0,3,0,6,5,2] [] [] t64347 = true := by
  decide +kernel
def t64346 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64346_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,3,0,6,5,2] [9] [] t64346 = true := by
  decide +kernel
def t64345 : CertTree := (.conflictDup 2 4 6 8)
theorem t64345_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,3,9,6,5,2] [] [] t64345 = true := by
  decide +kernel
def t64344 : CertTree := (.conflictDup 2 4 5 7)
theorem t64344_ok : checkTreeNode 12 85 10 [1,0,4,8,0,9,3,0,6,5,2] [] [] t64344 = true := by
  decide +kernel
def t64343 : CertTree := (.dual 20 [(2,p 0x2e5a0e44731439881cc3162882),(1,p 0x22420e1cc60e1882)] [])
theorem t64343_ok : checkTreeNode 12 85 10 [1,0,4,8,9,0,3,0,6,5,2] [] [] t64343 = true := by
  decide +kernel
def t64342 : CertTree := (.conflictDup 1 3 8 11)
theorem t64342_ok : checkTreeNode 12 85 10 [1,9,4,8,0,0,3,0,6,5,2] [] [] t64342 = true := by
  decide +kernel
def t64341 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t64341_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,3,0,6,5,2] [9] [] t64341 = true := by
  decide +kernel
def t64340 : CertTree := (.branch false t102375 [(1,t102376),(3,t102377),(4,t102378),(8,t102379)])
theorem t64340_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,3,6,0,5,2] [] [] t64340 = true := by
  dsimp only [t64340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102375_ok,t102376_ok,t102377_ok,t102378_ok,t102379_ok]
  decide +kernel
def t64339 : CertTree := (.branch false t102370 [(1,t102371),(3,t102372),(5,t102373),(8,t102374)])
theorem t64339_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,3,6,0,5,2] [] [] t64339 = true := by
  dsimp only [t64339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102370_ok,t102371_ok,t102372_ok,t102373_ok,t102374_ok]
  decide +kernel
def t64338 : CertTree := (.branch false t102365 [(1,t102366),(4,t102367),(5,t102368),(8,t102369)])
theorem t64338_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,3,6,0,5,2] [] [] t64338 = true := by
  dsimp only [t64338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102365_ok,t102366_ok,t102367_ok,t102368_ok,t102369_ok]
  decide +kernel
def t64337 : CertTree := (.branch false t102360 [(1,t102361),(3,t102362),(4,t102363),(7,t102364)])
theorem t64337_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,3,0,8,5,2] [] [] t64337 = true := by
  dsimp only [t64337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102360_ok,t102361_ok,t102362_ok,t102363_ok,t102364_ok]
  decide +kernel
def t64336 : CertTree := (.branch false t102355 [(1,t102356),(3,t102357),(4,t102358),(8,t102359)])
theorem t64336_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,3,8,0,5,2] [] [] t64336 = true := by
  dsimp only [t64336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102355_ok,t102356_ok,t102357_ok,t102358_ok,t102359_ok]
  decide +kernel
def t64335 : CertTree := (.branch false t102350 [(1,t102351),(3,t102352),(7,t102353),(8,t102354)])
theorem t64335_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,3,0,0,5,2] [] [] t64335 = true := by
  dsimp only [t64335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102350_ok,t102351_ok,t102352_ok,t102353_ok,t102354_ok]
  decide +kernel
def t64334 : CertTree := (.branch false t102345 [(1,t102346),(4,t102347),(7,t102348),(8,t102349)])
theorem t64334_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,3,0,0,5,2] [] [] t64334 = true := by
  dsimp only [t64334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102345_ok,t102346_ok,t102347_ok,t102348_ok,t102349_ok]
  decide +kernel
def t64333 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64333_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,3,9,8,5,2] [] [] t64333 = true := by
  decide +kernel
def t64332 : CertTree := (.conflictDup 4 6 8 11)
theorem t64332_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,3,0,8,5,2] [] [] t64332 = true := by
  decide +kernel
def t64331 : CertTree := (.conflictDup 3 5 8 11)
theorem t64331_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,3,0,8,5,2] [] [] t64331 = true := by
  decide +kernel
def t64330 : CertTree := (.conflictDup 1 3 8 10)
theorem t64330_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,3,0,8,5,2] [] [] t64330 = true := by
  decide +kernel
def t64329 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64329_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,3,0,8,5,2] [9] [] t64329 = true := by
  decide +kernel
def t64328 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64328_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,3,8,9,5,2] [] [] t64328 = true := by
  decide +kernel
def t64327 : CertTree := (.branch false t102341 [(1,t102342),(3,t102343),(8,t102344)])
theorem t64327_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,3,8,0,5,2] [] [] t64327 = true := by
  dsimp only [t64327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102341_ok,t102342_ok,t102343_ok,t102344_ok]
  decide +kernel
def t64326 : CertTree := (.dual 10000 [(893,p 0x5cb4a05a4e44831439881cc3162882),(178,p 0x2e5a502d2722398a18c4162882),(358,p 0x25290e1882)] [])
theorem t64326_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,3,8,0,5,2] [] [] t64326 = true := by
  decide +kernel
def t64325 : CertTree := (.advance 0 2 t102340)
theorem t64325_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,3,8,0,5,2] [] [] t64325 = true := by
  dsimp only [t64325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102340_ok]
  decide +kernel
def t64324 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64324_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,3,8,0,5,2] [9] [] t64324 = true := by
  decide +kernel
def t64323 : CertTree := (.conflictDup 4 6 8 10)
theorem t64323_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,3,0,9,5,2] [] [] t64323 = true := by
  decide +kernel
def t64322 : CertTree := (.branch false t102336 [(1,t102337),(3,t102338),(8,t102339)])
theorem t64322_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,3,9,0,5,2] [] [] t64322 = true := by
  dsimp only [t64322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102336_ok,t102337_ok,t102338_ok,t102339_ok]
  decide +kernel
def t64321 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64321_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,3,0,0,5,2] [] [] t64321 = true := by
  decide +kernel
def t64320 : CertTree := (.conflictDup 0 3 4 6)
theorem t64320_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,3,0,0,5,2] [] [] t64320 = true := by
  decide +kernel
def t64319 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t64319_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,3,0,0,5,2] [9] [] t64319 = true := by
  decide +kernel
def t64318 : CertTree := (.branch false t102331 [(3,t102332),(5,t102333),(7,t102334),(8,t102335)])
theorem t64318_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,3,0,0,5,2] [] [] t64318 = true := by
  dsimp only [t64318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102331_ok,t102332_ok,t102333_ok,t102334_ok,t102335_ok]
  decide +kernel
def t64317 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64317_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,3,9,8,5,2] [] [] t64317 = true := by
  decide +kernel
def t64316 : CertTree := (.advance 2 4 t102330)
theorem t64316_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,3,0,8,5,2] [] [] t64316 = true := by
  dsimp only [t64316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102330_ok]
  decide +kernel
def t64315 : CertTree := (.conflictDup 3 5 8 11)
theorem t64315_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,3,0,8,5,2] [] [] t64315 = true := by
  decide +kernel
def t64314 : CertTree := (.conflictDup 1 3 8 10)
theorem t64314_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,3,0,8,5,2] [] [] t64314 = true := by
  decide +kernel
def t64313 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t64313_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,3,0,8,5,2] [9] [] t64313 = true := by
  decide +kernel
def t64312 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64312_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,3,8,9,5,2] [] [] t64312 = true := by
  decide +kernel
def t64311 : CertTree := (.advance 2 4 t102329)
theorem t64311_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,3,8,0,5,2] [] [] t64311 = true := by
  dsimp only [t64311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102329_ok]
  decide +kernel
def t64310 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xa1082)] [])
theorem t64310_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,3,8,0,5,2] [] [] t64310 = true := by
  decide +kernel
def t64309 : CertTree := (.conflictDup 0 2 2 4)
theorem t64309_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,3,8,0,5,2] [] [] t64309 = true := by
  decide +kernel
def t64308 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64308_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,3,8,0,5,2] [9] [] t64308 = true := by
  decide +kernel
def t64307 : CertTree := (.advance 2 4 t102328)
theorem t64307_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,3,0,9,5,2] [] [] t64307 = true := by
  dsimp only [t64307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102328_ok]
  decide +kernel
def t64306 : CertTree := (.advance 2 4 t102327)
theorem t64306_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,3,9,0,5,2] [] [] t64306 = true := by
  dsimp only [t64306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102327_ok]
  decide +kernel
def t64305 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64305_ok : checkTreeNode 12 85 10 [1,0,4,6,9,8,3,0,0,5,2] [] [] t64305 = true := by
  decide +kernel
def t64304 : CertTree := (.conflictDup 0 2 2 4)
theorem t64304_ok : checkTreeNode 12 85 10 [1,9,4,6,0,8,3,0,0,5,2] [] [] t64304 = true := by
  decide +kernel
def t64303 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t64303_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,3,0,0,5,2] [9] [] t64303 = true := by
  decide +kernel
def t34414 : CertTree := (.conflictDup 6 8 8 10)
theorem t34414_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,3,8,6,5,2] [] [] t34414 = true := by
  decide +kernel
def t34413 : CertTree := (.conflictDup 5 7 8 10)
theorem t34413_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,3,0,6,5,2] [] [] t34413 = true := by
  decide +kernel
def t34412 : CertTree := (.branch false t64346 [(1,t64347),(3,t64348),(5,t64349),(7,t64350)])
theorem t34412_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,3,0,6,5,2] [] [] t34412 = true := by
  dsimp only [t34412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64346_ok,t64347_ok,t64348_ok,t64349_ok,t64350_ok]
  decide +kernel
def t34411 : CertTree := (.branch false t64341 [(1,t64342),(4,t64343),(5,t64344),(7,t64345)])
theorem t34411_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,3,0,6,5,2] [] [] t34411 = true := by
  dsimp only [t34411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64341_ok,t64342_ok,t64343_ok,t64344_ok,t64345_ok]
  decide +kernel
def t34410 : CertTree := (.conflictDup 0 3 8 11)
theorem t34410_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,3,0,6,5,2] [] [] t34410 = true := by
  decide +kernel
def t34409 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t34409_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,3,0,6,5,2] [8] [] t34409 = true := by
  decide +kernel
def t34408 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34408_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,3,6,8,5,2] [] [] t34408 = true := by
  decide +kernel
def t34407 : CertTree := (.advance 6 8 t64340)
theorem t34407_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,3,6,0,5,2] [] [] t34407 = true := by
  dsimp only [t34407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64340_ok]
  decide +kernel
def t34406 : CertTree := (.advance 6 8 t64339)
theorem t34406_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,3,6,0,5,2] [] [] t34406 = true := by
  dsimp only [t34406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64339_ok]
  decide +kernel
def t34405 : CertTree := (.advance 6 8 t64338)
theorem t34405_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,3,6,0,5,2] [] [] t34405 = true := by
  dsimp only [t34405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64338_ok]
  decide +kernel
def t34404 : CertTree := (.conflictDup 0 2 6 8)
theorem t34404_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,3,6,0,5,2] [] [] t34404 = true := by
  decide +kernel
def t34403 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34403_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,3,6,0,5,2] [8] [] t34403 = true := by
  decide +kernel
def t34402 : CertTree := (.advance 5 7 t64337)
theorem t34402_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,3,0,8,5,2] [] [] t34402 = true := by
  dsimp only [t34402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64337_ok]
  decide +kernel
def t34401 : CertTree := (.advance 5 7 t64336)
theorem t34401_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,3,8,0,5,2] [] [] t34401 = true := by
  dsimp only [t34401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64336_ok]
  decide +kernel
def t34400 : CertTree := (.advance 5 7 t64335)
theorem t34400_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,3,0,0,5,2] [] [] t34400 = true := by
  dsimp only [t34400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64335_ok]
  decide +kernel
def t34399 : CertTree := (.advance 5 7 t64334)
theorem t34399_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,3,0,0,5,2] [] [] t34399 = true := by
  dsimp only [t34399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64334_ok]
  decide +kernel
def t34398 : CertTree := (.conflictDup 0 2 5 7)
theorem t34398_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,3,0,0,5,2] [] [] t34398 = true := by
  decide +kernel
def t34397 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t34397_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,3,0,0,5,2] [8] [] t34397 = true := by
  decide +kernel
def t34396 : CertTree := (.branch false t64329 [(1,t64330),(3,t64331),(5,t64332),(7,t64333)])
theorem t34396_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,0,8,5,2] [] [] t34396 = true := by
  dsimp only [t34396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64329_ok,t64330_ok,t64331_ok,t64332_ok,t64333_ok]
  decide +kernel
def t34395 : CertTree := (.branch false t64324 [(1,t64325),(3,t64326),(5,t64327),(8,t64328)])
theorem t34395_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,8,0,5,2] [] [] t34395 = true := by
  dsimp only [t34395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64324_ok,t64325_ok,t64326_ok,t64327_ok,t64328_ok]
  decide +kernel
def t34394 : CertTree := (.branch false t64319 [(1,t64320),(3,t64321),(7,t64322),(8,t64323)])
theorem t34394_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,3,0,0,5,2] [] [] t34394 = true := by
  dsimp only [t34394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64319_ok,t64320_ok,t64321_ok,t64322_ok,t64323_ok]
  decide +kernel
def t34393 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t34393_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,3,0,0,5,2] [] [] t34393 = true := by
  decide +kernel
def t34392 : CertTree := (.advance 0 2 t64318)
theorem t34392_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,3,0,0,5,2] [] [] t34392 = true := by
  dsimp only [t34392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64318_ok]
  decide +kernel
def t34391 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34391_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,3,0,0,5,2] [8] [] t34391 = true := by
  decide +kernel
def t34390 : CertTree := (.branch false t64313 [(1,t64314),(4,t64315),(5,t64316),(7,t64317)])
theorem t34390_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,3,0,8,5,2] [] [] t34390 = true := by
  dsimp only [t34390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64313_ok,t64314_ok,t64315_ok,t64316_ok,t64317_ok]
  decide +kernel
def t34389 : CertTree := (.branch false t64308 [(1,t64309),(4,t64310),(5,t64311),(8,t64312)])
theorem t34389_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,3,8,0,5,2] [] [] t34389 = true := by
  dsimp only [t34389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64308_ok,t64309_ok,t64310_ok,t64311_ok,t64312_ok]
  decide +kernel
def t34388 : CertTree := (.branch false t64303 [(1,t64304),(4,t64305),(7,t64306),(8,t64307)])
theorem t34388_ok : checkTreeNode 12 85 9 [1,0,4,6,0,8,3,0,0,5,2] [] [] t34388 = true := by
  dsimp only [t34388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64303_ok,t64304_ok,t64305_ok,t64306_ok,t64307_ok]
  decide +kernel
def t34387 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t34387_ok : checkTreeNode 12 85 9 [1,0,4,6,8,0,3,0,0,5,2] [] [] t34387 = true := by
  decide +kernel
def t34386 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t34386_ok : checkTreeNode 12 85 9 [1,8,4,6,0,0,3,0,0,5,2] [] [] t34386 = true := by
  decide +kernel
def t34385 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34385_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,3,0,0,5,2] [8] [] t34385 = true := by
  decide +kernel
def t17370 : CertTree := (.branch false t34409 [(1,t34410),(3,t34411),(4,t34412),(5,t34413),(7,t34414)])
theorem t17370_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,3,0,6,5,2] [] [] t17370 = true := by
  dsimp only [t17370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34409_ok,t34410_ok,t34411_ok,t34412_ok,t34413_ok,t34414_ok]
  decide +kernel
def t17369 : CertTree := (.branch false t34403 [(1,t34404),(3,t34405),(4,t34406),(5,t34407),(8,t34408)])
theorem t17369_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,3,6,0,5,2] [] [] t17369 = true := by
  dsimp only [t17369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34403_ok,t34404_ok,t34405_ok,t34406_ok,t34407_ok,t34408_ok]
  decide +kernel
def t17368 : CertTree := (.branch false t34397 [(1,t34398),(3,t34399),(4,t34400),(7,t34401),(8,t34402)])
theorem t17368_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,3,0,0,5,2] [] [] t17368 = true := by
  dsimp only [t17368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34397_ok,t34398_ok,t34399_ok,t34400_ok,t34401_ok,t34402_ok]
  decide +kernel
def t17367 : CertTree := (.branch false t34391 [(1,t34392),(3,t34393),(5,t34394),(7,t34395),(8,t34396)])
theorem t17367_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,3,0,0,5,2] [] [] t17367 = true := by
  dsimp only [t17367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34391_ok,t34392_ok,t34393_ok,t34394_ok,t34395_ok,t34396_ok]
  decide +kernel
def t17366 : CertTree := (.branch false t34385 [(1,t34386),(4,t34387),(5,t34388),(7,t34389),(8,t34390)])
theorem t17366_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,3,0,0,5,2] [] [] t17366 = true := by
  dsimp only [t17366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34385_ok,t34386_ok,t34387_ok,t34388_ok,t34389_ok,t34390_ok]
  decide +kernel
def t8085 : CertTree := (.advance 9 11 t17370)
theorem t8085_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,0,6,5,2] [] [] t8085 = true := by
  dsimp only [t8085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17370_ok]
  decide +kernel
def t8084 : CertTree := (.advance 9 11 t17369)
theorem t8084_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,6,0,5,2] [] [] t8084 = true := by
  dsimp only [t8084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17369_ok]
  decide +kernel
def t8083 : CertTree := (.advance 9 11 t17368)
theorem t8083_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,3,0,0,5,2] [] [] t8083 = true := by
  dsimp only [t8083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17368_ok]
  decide +kernel
def t8082 : CertTree := (.advance 9 11 t17367)
theorem t8082_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,3,0,0,5,2] [] [] t8082 = true := by
  dsimp only [t8082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17367_ok]
  decide +kernel
def t8081 : CertTree := (.advance 9 11 t17366)
theorem t8081_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,3,0,0,5,2] [] [] t8081 = true := by
  dsimp only [t8081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17366_ok]
  decide +kernel
def t8080 : CertTree := (.conflictDup 0 2 9 11)
theorem t8080_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,3,0,0,5,2] [] [] t8080 = true := by
  decide +kernel
def t8079 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t8079_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,3,0,0,5,2] [6] [] t8079 = true := by
  decide +kernel
def t3076 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t3076_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,0,0,0,2] [5] [] t3076 = true := by
  decide +kernel
def t3075 : CertTree := (.branch false t8079 [(1,t8080),(3,t8081),(4,t8082),(5,t8083),(7,t8084),(8,t8085)])
theorem t3075_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,3,0,0,5,2] [] [] t3075 = true := by
  dsimp only [t3075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8079_ok,t8080_ok,t8081_ok,t8082_ok,t8083_ok,t8084_ok,t8085_ok]
  decide +kernel
end Pure12L85
