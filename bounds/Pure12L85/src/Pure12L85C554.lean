import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211155 : CertTree := (.conflictDup 3 5 8 11)
theorem t211155_ok : checkTreeNode 12 85 19 [1,10,6,14,9,4,8,7,18,2,3] [] [] t211155 = true := by
  decide +kernel
def t211154 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211154_ok : checkTreeNode 12 85 19 [1,10,6,14,9,4,8,7,0,2,3] [18] [] t211154 = true := by
  decide +kernel
def t211153 : CertTree := (.conflictDup 4 7 8 11)
theorem t211153_ok : checkTreeNode 12 85 19 [1,8,6,13,12,4,7,10,18,2,3] [] [] t211153 = true := by
  decide +kernel
def t211152 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211152_ok : checkTreeNode 12 85 19 [1,8,6,13,12,4,7,10,0,2,3] [18] [] t211152 = true := by
  decide +kernel
def t210977 : CertTree := (.branch false t211154 [(8,t211155)])
theorem t210977_ok : checkTreeNode 12 85 18 [1,10,6,14,9,4,8,7,0,2,3] [] [] t210977 = true := by
  dsimp only [t210977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211154_ok,t211155_ok]
  decide +kernel
def t210976 : CertTree := (.branch false t211152 [(8,t211153)])
theorem t210976_ok : checkTreeNode 12 85 18 [1,8,6,13,12,4,7,10,0,2,3] [] [] t210976 = true := by
  dsimp only [t210976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211152_ok,t211153_ok]
  decide +kernel
def t210413 : CertTree := (.advance 0 3 t210977)
theorem t210413_ok : checkTreeNode 12 85 17 [1,10,6,14,9,4,8,7,0,2,3] [] [] t210413 = true := by
  dsimp only [t210413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210977_ok]
  decide +kernel
def t210412 : CertTree := (.advance 6 8 t210976)
theorem t210412_ok : checkTreeNode 12 85 17 [1,8,6,13,12,4,7,10,0,2,3] [] [] t210412 = true := by
  dsimp only [t210412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210976_ok]
  decide +kernel
def t208868 : CertTree := (.advance 1 3 t210413)
theorem t208868_ok : checkTreeNode 12 85 16 [1,10,6,14,9,4,8,7,0,2,3] [] [] t208868 = true := by
  dsimp only [t208868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210413_ok]
  decide +kernel
def t208867 : CertTree := (.advance 4 6 t210412)
theorem t208867_ok : checkTreeNode 12 85 16 [1,8,6,13,12,4,7,10,0,2,3] [] [] t208867 = true := by
  dsimp only [t208867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210412_ok]
  decide +kernel
def t203766 : CertTree := (.conflictDup 5 8 8 11)
theorem t203766_ok : checkTreeNode 12 85 15 [1,10,6,0,9,4,8,7,14,2,3] [] [] t203766 = true := by
  decide +kernel
def t203765 : CertTree := (.advance 6 8 t208868)
theorem t203765_ok : checkTreeNode 12 85 15 [1,10,6,14,9,4,8,7,0,2,3] [] [] t203765 = true := by
  dsimp only [t203765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208868_ok]
  decide +kernel
def t203764 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203764_ok : checkTreeNode 12 85 15 [1,10,6,0,9,4,8,7,0,2,3] [14] [] t203764 = true := by
  decide +kernel
def t203763 : CertTree := (.advance 0 3 t208867)
theorem t203763_ok : checkTreeNode 12 85 15 [1,8,6,13,12,4,7,10,0,2,3] [] [] t203763 = true := by
  dsimp only [t203763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208867_ok]
  decide +kernel
def t191514 : CertTree := (.branch false t203764 [(3,t203765),(8,t203766)])
theorem t191514_ok : checkTreeNode 12 85 14 [1,10,6,0,9,4,8,7,0,2,3] [] [] t191514 = true := by
  dsimp only [t191514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203764_ok,t203765_ok,t203766_ok]
  decide +kernel
def t191513 : CertTree := (.conflictDup 1 3 8 10)
theorem t191513_ok : checkTreeNode 12 85 14 [1,9,6,11,8,4,0,7,13,2,3] [] [] t191513 = true := by
  decide +kernel
def t191512 : CertTree := (.conflictDup 2 4 5 7)
theorem t191512_ok : checkTreeNode 12 85 14 [1,9,6,11,8,4,13,7,0,2,3] [] [] t191512 = true := by
  decide +kernel
def t191511 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191511_ok : checkTreeNode 12 85 14 [1,9,6,11,8,4,0,7,0,2,3] [13] [] t191511 = true := by
  decide +kernel
def t191510 : CertTree := (.conflictDup 0 3 8 10)
theorem t191510_ok : checkTreeNode 12 85 14 [1,8,6,0,12,4,7,10,13,2,3] [] [] t191510 = true := by
  decide +kernel
def t191509 : CertTree := (.advance 1 3 t203763)
theorem t191509_ok : checkTreeNode 12 85 14 [1,8,6,13,12,4,7,10,0,2,3] [] [] t191509 = true := by
  dsimp only [t191509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203763_ok]
  decide +kernel
def t191508 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191508_ok : checkTreeNode 12 85 14 [1,8,6,0,12,4,7,10,0,2,3] [13] [] t191508 = true := by
  decide +kernel
def t191507 : CertTree := (.conflictDup 2 4 8 11)
theorem t191507_ok : checkTreeNode 12 85 14 [1,8,6,12,0,4,7,10,13,2,3] [] [] t191507 = true := by
  decide +kernel
def t191506 : CertTree := (.conflictDup 4 6 6 8)
theorem t191506_ok : checkTreeNode 12 85 14 [1,8,6,12,13,4,7,10,0,2,3] [] [] t191506 = true := by
  decide +kernel
def t191505 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191505_ok : checkTreeNode 12 85 14 [1,8,6,12,0,4,7,10,0,2,3] [13] [] t191505 = true := by
  decide +kernel
def t191504 : CertTree := (.conflictDup 0 3 8 10)
theorem t191504_ok : checkTreeNode 12 85 14 [1,8,6,10,0,4,7,12,13,2,3] [] [] t191504 = true := by
  decide +kernel
def t191503 : CertTree := (.conflictDup 3 5 5 8)
theorem t191503_ok : checkTreeNode 12 85 14 [1,8,6,10,13,4,7,12,0,2,3] [] [] t191503 = true := by
  decide +kernel
def t191502 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191502_ok : checkTreeNode 12 85 14 [1,8,6,10,0,4,7,12,0,2,3] [13] [] t191502 = true := by
  decide +kernel
def t191501 : CertTree := (.conflictDup 5 7 8 11)
theorem t191501_ok : checkTreeNode 12 85 14 [1,9,6,0,7,4,13,8,12,2,3] [] [] t191501 = true := by
  decide +kernel
def t191500 : CertTree := (.conflictDup 3 5 7 9)
theorem t191500_ok : checkTreeNode 12 85 14 [1,9,6,13,7,4,0,8,12,2,3] [] [] t191500 = true := by
  decide +kernel
def t191499 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t191499_ok : checkTreeNode 12 85 14 [1,9,6,0,7,4,0,8,12,2,3] [13] [] t191499 = true := by
  decide +kernel
def t191498 : CertTree := (.conflictDup 2 4 8 11)
theorem t191498_ok : checkTreeNode 12 85 14 [1,9,6,12,7,4,0,8,13,2,3] [] [] t191498 = true := by
  decide +kernel
def t191497 : CertTree := (.conflictDup 2 5 5 8)
theorem t191497_ok : checkTreeNode 12 85 14 [1,9,6,12,7,4,13,8,0,2,3] [] [] t191497 = true := by
  decide +kernel
def t191496 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191496_ok : checkTreeNode 12 85 14 [1,9,6,12,7,4,0,8,0,2,3] [13] [] t191496 = true := by
  decide +kernel
def t191495 : CertTree := (.conflictDup 0 3 8 10)
theorem t191495_ok : checkTreeNode 12 85 14 [1,8,6,0,7,4,12,10,13,2,3] [] [] t191495 = true := by
  decide +kernel
def t191494 : CertTree := (.conflictDup 2 5 5 8)
theorem t191494_ok : checkTreeNode 12 85 14 [1,8,6,13,7,4,12,10,0,2,3] [] [] t191494 = true := by
  decide +kernel
def t191493 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191493_ok : checkTreeNode 12 85 14 [1,8,6,0,7,4,12,10,0,2,3] [13] [] t191493 = true := by
  decide +kernel
def t191492 : CertTree := (.conflictDup 2 4 8 11)
theorem t191492_ok : checkTreeNode 12 85 14 [1,8,6,12,7,4,0,10,13,2,3] [] [] t191492 = true := by
  decide +kernel
def t191491 : CertTree := (.conflictDup 3 6 6 8)
theorem t191491_ok : checkTreeNode 12 85 14 [1,8,6,12,7,4,13,10,0,2,3] [] [] t191491 = true := by
  decide +kernel
def t191490 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191490_ok : checkTreeNode 12 85 14 [1,8,6,12,7,4,0,10,0,2,3] [13] [] t191490 = true := by
  decide +kernel
def t167072 : CertTree := (.advance 4 6 t191514)
theorem t167072_ok : checkTreeNode 12 85 13 [1,10,6,0,9,4,8,7,0,2,3] [] [] t167072 = true := by
  dsimp only [t167072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191514_ok]
  decide +kernel
def t167071 : CertTree := (.branch false t191511 [(6,t191512),(8,t191513)])
theorem t167071_ok : checkTreeNode 12 85 13 [1,9,6,11,8,4,0,7,0,2,3] [] [] t167071 = true := by
  dsimp only [t167071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191511_ok,t191512_ok,t191513_ok]
  decide +kernel
def t167070 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t167070_ok : checkTreeNode 12 85 13 [1,0,6,9,0,4,7,12,8,2,3] [] [] t167070 = true := by
  decide +kernel
def t167069 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2105122082),(7,p 0x21080a1082)] [])
theorem t167069_ok : checkTreeNode 12 85 13 [1,0,6,9,12,4,7,0,8,2,3] [] [] t167069 = true := by
  decide +kernel
def t167068 : CertTree := (.conflictDup 0 2 8 11)
theorem t167068_ok : checkTreeNode 12 85 13 [1,12,6,9,0,4,7,0,8,2,3] [] [] t167068 = true := by
  decide +kernel
def t167067 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t167067_ok : checkTreeNode 12 85 13 [1,0,6,9,0,4,7,0,8,2,3] [12] [] t167067 = true := by
  decide +kernel
def t167066 : CertTree := (.conflictDup 2 4 8 10)
theorem t167066_ok : checkTreeNode 12 85 13 [1,9,6,8,0,4,7,0,12,2,3] [] [] t167066 = true := by
  decide +kernel
def t167065 : CertTree := (.conflictDup 1 4 5 8)
theorem t167065_ok : checkTreeNode 12 85 13 [1,9,6,8,0,4,7,12,0,2,3] [] [] t167065 = true := by
  decide +kernel
def t167064 : CertTree := (.conflictDup 1 4 4 7)
theorem t167064_ok : checkTreeNode 12 85 13 [1,9,6,8,12,4,7,0,0,2,3] [] [] t167064 = true := by
  decide +kernel
def t167063 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167063_ok : checkTreeNode 12 85 13 [1,9,6,8,0,4,7,0,0,2,3] [12] [] t167063 = true := by
  decide +kernel
def t167062 : CertTree := (.conflictDup 6 8 8 11)
theorem t167062_ok : checkTreeNode 12 85 13 [1,8,6,0,0,4,7,10,12,2,3] [] [] t167062 = true := by
  decide +kernel
def t167061 : CertTree := (.branch false t191508 [(3,t191509),(8,t191510)])
theorem t167061_ok : checkTreeNode 12 85 13 [1,8,6,0,12,4,7,10,0,2,3] [] [] t167061 = true := by
  dsimp only [t167061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191508_ok,t191509_ok,t191510_ok]
  decide +kernel
def t167060 : CertTree := (.branch false t191505 [(4,t191506),(8,t191507)])
theorem t167060_ok : checkTreeNode 12 85 13 [1,8,6,12,0,4,7,10,0,2,3] [] [] t167060 = true := by
  dsimp only [t167060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191505_ok,t191506_ok,t191507_ok]
  decide +kernel
def t167059 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t167059_ok : checkTreeNode 12 85 13 [1,8,6,0,0,4,7,10,0,2,3] [12] [] t167059 = true := by
  decide +kernel
def t167058 : CertTree := (.conflictDup 1 3 8 10)
theorem t167058_ok : checkTreeNode 12 85 13 [1,8,6,10,0,4,7,0,12,2,3] [] [] t167058 = true := by
  decide +kernel
def t167057 : CertTree := (.branch false t191502 [(4,t191503),(8,t191504)])
theorem t167057_ok : checkTreeNode 12 85 13 [1,8,6,10,0,4,7,12,0,2,3] [] [] t167057 = true := by
  dsimp only [t167057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191502_ok,t191503_ok,t191504_ok]
  decide +kernel
def t167056 : CertTree := (.conflictDup 2 4 4 6)
theorem t167056_ok : checkTreeNode 12 85 13 [1,8,6,10,12,4,7,0,0,2,3] [] [] t167056 = true := by
  decide +kernel
def t167055 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167055_ok : checkTreeNode 12 85 13 [1,8,6,10,0,4,7,0,0,2,3] [12] [] t167055 = true := by
  decide +kernel
def t167054 : CertTree := (.branch false t191499 [(3,t191500),(6,t191501)])
theorem t167054_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,0,8,12,2,3] [] [] t167054 = true := by
  dsimp only [t167054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191499_ok,t191500_ok,t191501_ok]
  decide +kernel
def t167053 : CertTree := (.conflictDup 0 3 5 7)
theorem t167053_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,12,8,0,2,3] [] [] t167053 = true := by
  decide +kernel
def t167052 : CertTree := (.branch false t191496 [(6,t191497),(8,t191498)])
theorem t167052_ok : checkTreeNode 12 85 13 [1,9,6,12,7,4,0,8,0,2,3] [] [] t167052 = true := by
  dsimp only [t167052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191496_ok,t191497_ok,t191498_ok]
  decide +kernel
def t167051 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167051_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,0,8,0,2,3] [12] [] t167051 = true := by
  decide +kernel
def t167050 : CertTree := (.conflictDup 1 3 8 10)
theorem t167050_ok : checkTreeNode 12 85 13 [1,8,6,0,7,4,0,10,12,2,3] [] [] t167050 = true := by
  decide +kernel
def t167049 : CertTree := (.branch false t191493 [(3,t191494),(8,t191495)])
theorem t167049_ok : checkTreeNode 12 85 13 [1,8,6,0,7,4,12,10,0,2,3] [] [] t167049 = true := by
  dsimp only [t167049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191493_ok,t191494_ok,t191495_ok]
  decide +kernel
def t167048 : CertTree := (.branch false t191490 [(6,t191491),(8,t191492)])
theorem t167048_ok : checkTreeNode 12 85 13 [1,8,6,12,7,4,0,10,0,2,3] [] [] t167048 = true := by
  dsimp only [t167048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191490_ok,t191491_ok,t191492_ok]
  decide +kernel
def t167047 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t167047_ok : checkTreeNode 12 85 13 [1,8,6,0,7,4,0,10,0,2,3] [12] [] t167047 = true := by
  decide +kernel
def t167046 : CertTree := (.conflictDup 0 3 8 10)
theorem t167046_ok : checkTreeNode 12 85 13 [1,7,6,10,11,4,0,9,12,2,3] [] [] t167046 = true := by
  decide +kernel
def t167045 : CertTree := (.conflictDup 3 5 6 8)
theorem t167045_ok : checkTreeNode 12 85 13 [1,7,6,10,11,4,12,9,0,2,3] [] [] t167045 = true := by
  decide +kernel
def t167044 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167044_ok : checkTreeNode 12 85 13 [1,7,6,10,11,4,0,9,0,2,3] [12] [] t167044 = true := by
  decide +kernel
def t131310 : CertTree := (.advance 5 7 t167072)
theorem t131310_ok : checkTreeNode 12 85 12 [1,10,6,0,9,4,8,7,0,2,3] [] [] t131310 = true := by
  dsimp only [t131310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167072_ok]
  decide +kernel
def t131309 : CertTree := (.conflictDup 0 3 8 11)
theorem t131309_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,7,11,2,3] [] [] t131309 = true := by
  decide +kernel
def t131308 : CertTree := (.conflictDup 1 3 5 7)
theorem t131308_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,11,7,0,2,3] [] [] t131308 = true := by
  decide +kernel
def t131307 : CertTree := (.advance 4 6 t167071)
theorem t131307_ok : checkTreeNode 12 85 12 [1,9,6,11,8,4,0,7,0,2,3] [] [] t131307 = true := by
  dsimp only [t131307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167071_ok]
  decide +kernel
def t131306 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131306_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,7,0,2,3] [11] [] t131306 = true := by
  decide +kernel
def t131305 : CertTree := (.conflictDup 0 3 8 11)
theorem t131305_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,0,7,11,2,3] [] [] t131305 = true := by
  decide +kernel
def t131304 : CertTree := (.conflictDup 1 3 5 7)
theorem t131304_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,11,7,0,2,3] [] [] t131304 = true := by
  decide +kernel
def t131303 : CertTree := (.conflictDup 1 3 4 6)
theorem t131303_ok : checkTreeNode 12 85 12 [1,9,6,8,11,4,0,7,0,2,3] [] [] t131303 = true := by
  decide +kernel
def t131302 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131302_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,0,7,0,2,3] [11] [] t131302 = true := by
  decide +kernel
def t131301 : CertTree := (.conflictDup 2 4 8 11)
theorem t131301_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,7,11,2,3] [] [] t131301 = true := by
  decide +kernel
def t131300 : CertTree := (.conflictDup 0 3 5 7)
theorem t131300_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,11,7,0,2,3] [] [] t131300 = true := by
  decide +kernel
def t131299 : CertTree := (.conflictDup 0 3 4 6)
theorem t131299_ok : checkTreeNode 12 85 12 [1,8,6,10,11,4,0,7,0,2,3] [] [] t131299 = true := by
  decide +kernel
def t131298 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131298_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,7,0,2,3] [11] [] t131298 = true := by
  decide +kernel
def t131297 : CertTree := (.branch false t167067 [(1,t167068),(4,t167069),(7,t167070)])
theorem t131297_ok : checkTreeNode 12 85 12 [1,0,6,9,0,4,7,0,8,2,3] [] [] t131297 = true := by
  dsimp only [t131297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167067_ok,t167068_ok,t167069_ok,t167070_ok]
  decide +kernel
def t131296 : CertTree := (.branch false t167063 [(4,t167064),(7,t167065),(8,t167066)])
theorem t131296_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,7,0,0,2,3] [] [] t131296 = true := by
  dsimp only [t131296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167063_ok,t167064_ok,t167065_ok,t167066_ok]
  decide +kernel
def t131295 : CertTree := (.branch false t167059 [(3,t167060),(4,t167061),(8,t167062)])
theorem t131295_ok : checkTreeNode 12 85 12 [1,8,6,0,0,4,7,10,0,2,3] [] [] t131295 = true := by
  dsimp only [t131295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167059_ok,t167060_ok,t167061_ok,t167062_ok]
  decide +kernel
def t131294 : CertTree := (.branch false t167055 [(4,t167056),(7,t167057),(8,t167058)])
theorem t131294_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,7,0,0,2,3] [] [] t131294 = true := by
  dsimp only [t131294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167055_ok,t167056_ok,t167057_ok,t167058_ok]
  decide +kernel
def t131293 : CertTree := (.branch false t167051 [(3,t167052),(6,t167053),(8,t167054)])
theorem t131293_ok : checkTreeNode 12 85 12 [1,9,6,0,7,4,0,8,0,2,3] [] [] t131293 = true := by
  dsimp only [t131293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167051_ok,t167052_ok,t167053_ok,t167054_ok]
  decide +kernel
def t131292 : CertTree := (.branch false t167047 [(3,t167048),(6,t167049),(8,t167050)])
theorem t131292_ok : checkTreeNode 12 85 12 [1,8,6,0,7,4,0,10,0,2,3] [] [] t131292 = true := by
  dsimp only [t131292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167047_ok,t167048_ok,t167049_ok,t167050_ok]
  decide +kernel
def t131291 : CertTree := (.conflictDup 0 3 8 11)
theorem t131291_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,0,8,11,2,3] [] [] t131291 = true := by
  decide +kernel
def t131290 : CertTree := (.conflictDup 0 4 5 8)
theorem t131290_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,11,8,0,2,3] [] [] t131290 = true := by
  decide +kernel
def t131289 : CertTree := (.conflictDup 1 3 4 6)
theorem t131289_ok : checkTreeNode 12 85 12 [1,9,6,7,11,4,0,8,0,2,3] [] [] t131289 = true := by
  decide +kernel
def t131288 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131288_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,0,8,0,2,3] [11] [] t131288 = true := by
  decide +kernel
def t131287 : CertTree := (.conflictDup 0 3 8 11)
theorem t131287_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,8,0,11,2,3] [] [] t131287 = true := by
  decide +kernel
def t131286 : CertTree := (.conflictDup 0 4 5 8)
theorem t131286_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,8,11,0,2,3] [] [] t131286 = true := by
  decide +kernel
def t131285 : CertTree := (.conflictDup 0 4 4 7)
theorem t131285_ok : checkTreeNode 12 85 12 [1,9,6,7,11,4,8,0,0,2,3] [] [] t131285 = true := by
  decide +kernel
def t131284 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131284_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,8,0,0,2,3] [11] [] t131284 = true := by
  decide +kernel
def t131283 : CertTree := (.conflictDup 2 4 8 10)
theorem t131283_ok : checkTreeNode 12 85 12 [1,8,6,7,0,4,0,10,11,2,3] [] [] t131283 = true := by
  decide +kernel
def t131282 : CertTree := (.conflictDup 1 4 6 8)
theorem t131282_ok : checkTreeNode 12 85 12 [1,8,6,7,0,4,11,10,0,2,3] [] [] t131282 = true := by
  decide +kernel
def t131281 : CertTree := (.conflictDup 0 3 4 6)
theorem t131281_ok : checkTreeNode 12 85 12 [1,8,6,7,11,4,0,10,0,2,3] [] [] t131281 = true := by
  decide +kernel
def t131280 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131280_ok : checkTreeNode 12 85 12 [1,8,6,7,0,4,0,10,0,2,3] [11] [] t131280 = true := by
  decide +kernel
def t131279 : CertTree := (.conflictDup 2 4 8 11)
theorem t131279_ok : checkTreeNode 12 85 12 [1,7,6,10,0,4,0,9,11,2,3] [] [] t131279 = true := by
  decide +kernel
def t131278 : CertTree := (.conflictDup 0 4 5 8)
theorem t131278_ok : checkTreeNode 12 85 12 [1,7,6,10,0,4,11,9,0,2,3] [] [] t131278 = true := by
  decide +kernel
def t131277 : CertTree := (.branch false t167044 [(6,t167045),(8,t167046)])
theorem t131277_ok : checkTreeNode 12 85 12 [1,7,6,10,11,4,0,9,0,2,3] [] [] t131277 = true := by
  dsimp only [t131277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167044_ok,t167045_ok,t167046_ok]
  decide +kernel
def t131276 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131276_ok : checkTreeNode 12 85 12 [1,7,6,10,0,4,0,9,0,2,3] [11] [] t131276 = true := by
  decide +kernel
def t131275 : CertTree := (.conflictDup 1 3 8 10)
theorem t131275_ok : checkTreeNode 12 85 12 [1,7,6,9,0,4,0,10,11,2,3] [] [] t131275 = true := by
  decide +kernel
def t131274 : CertTree := (.conflictDup 2 4 5 7)
theorem t131274_ok : checkTreeNode 12 85 12 [1,7,6,9,0,4,11,10,0,2,3] [] [] t131274 = true := by
  decide +kernel
def t131273 : CertTree := (.conflictDup 2 4 4 6)
theorem t131273_ok : checkTreeNode 12 85 12 [1,7,6,9,11,4,0,10,0,2,3] [] [] t131273 = true := by
  decide +kernel
def t131272 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131272_ok : checkTreeNode 12 85 12 [1,7,6,9,0,4,0,10,0,2,3] [11] [] t131272 = true := by
  decide +kernel
def t93293 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t93293_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,0,10,7,2,3] [] [] t93293 = true := by
  decide +kernel
def t93292 : CertTree := (.conflictDup 2 4 5 7)
theorem t93292_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,10,0,7,2,3] [] [] t93292 = true := by
  decide +kernel
def t93291 : CertTree := (.conflictDup 2 4 4 6)
theorem t93291_ok : checkTreeNode 12 85 11 [1,0,6,8,10,4,0,0,7,2,3] [] [] t93291 = true := by
  decide +kernel
def t93290 : CertTree := (.dual 10002 [(1429,p 0x5d11ce61a3148),(1428,p 0x113c7398314a),(1429,p 0x113c7398294a)] [])
theorem t93290_ok : checkTreeNode 12 85 11 [1,10,6,8,0,4,0,0,7,2,3] [] [] t93290 = true := by
  decide +kernel
def t93289 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t93289_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,0,0,7,2,3] [10] [] t93289 = true := by
  decide +kernel
def t93288 : CertTree := (.conflictDup 6 8 8 11)
theorem t93288_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,8,7,10,2,3] [] [] t93288 = true := by
  decide +kernel
def t93287 : CertTree := (.conflictDup 3 5 5 8)
theorem t93287_ok : checkTreeNode 12 85 11 [1,0,6,10,9,4,8,7,0,2,3] [] [] t93287 = true := by
  decide +kernel
def t93286 : CertTree := (.advance 0 2 t131310)
theorem t93286_ok : checkTreeNode 12 85 11 [1,10,6,0,9,4,8,7,0,2,3] [] [] t93286 = true := by
  dsimp only [t93286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131310_ok]
  decide +kernel
def t93285 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93285_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,8,7,0,2,3] [10] [] t93285 = true := by
  decide +kernel
def t93284 : CertTree := (.conflictDup 4 6 8 10)
theorem t93284_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,9,7,10,2,3] [] [] t93284 = true := by
  decide +kernel
def t93283 : CertTree := (.conflictDup 2 4 6 8)
theorem t93283_ok : checkTreeNode 12 85 11 [1,0,6,10,8,4,9,7,0,2,3] [] [] t93283 = true := by
  decide +kernel
def t93282 : CertTree := (.conflictDup 1 3 6 8)
theorem t93282_ok : checkTreeNode 12 85 11 [1,10,6,0,8,4,9,7,0,2,3] [] [] t93282 = true := by
  decide +kernel
def t93281 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93281_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,9,7,0,2,3] [10] [] t93281 = true := by
  decide +kernel
def t93280 : CertTree := (.branch false t131306 [(3,t131307),(6,t131308),(8,t131309)])
theorem t93280_ok : checkTreeNode 12 85 11 [1,9,6,0,8,4,0,7,0,2,3] [] [] t93280 = true := by
  dsimp only [t93280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131306_ok,t131307_ok,t131308_ok,t131309_ok]
  decide +kernel
def t93279 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93279_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,9,7,10,2,3] [] [] t93279 = true := by
  decide +kernel
def t93278 : CertTree := (.conflictDup 2 4 4 6)
theorem t93278_ok : checkTreeNode 12 85 11 [1,0,6,8,10,4,9,7,0,2,3] [] [] t93278 = true := by
  decide +kernel
def t93277 : CertTree := (.conflictDup 1 3 6 8)
theorem t93277_ok : checkTreeNode 12 85 11 [1,10,6,8,0,4,9,7,0,2,3] [] [] t93277 = true := by
  decide +kernel
def t93276 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93276_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,9,7,0,2,3] [10] [] t93276 = true := by
  decide +kernel
def t93275 : CertTree := (.branch false t131302 [(4,t131303),(6,t131304),(8,t131305)])
theorem t93275_ok : checkTreeNode 12 85 11 [1,9,6,8,0,4,0,7,0,2,3] [] [] t93275 = true := by
  dsimp only [t93275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131302_ok,t131303_ok,t131304_ok,t131305_ok]
  decide +kernel
def t93274 : CertTree := (.conflictDup 0 3 8 11)
theorem t93274_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,7,10,2,3] [] [] t93274 = true := by
  decide +kernel
def t93273 : CertTree := (.conflictDup 1 3 5 7)
theorem t93273_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,10,7,0,2,3] [] [] t93273 = true := by
  decide +kernel
def t93272 : CertTree := (.conflictDup 1 3 4 6)
theorem t93272_ok : checkTreeNode 12 85 11 [1,8,6,0,10,4,0,7,0,2,3] [] [] t93272 = true := by
  decide +kernel
def t93271 : CertTree := (.branch false t131298 [(4,t131299),(6,t131300),(8,t131301)])
theorem t93271_ok : checkTreeNode 12 85 11 [1,8,6,10,0,4,0,7,0,2,3] [] [] t93271 = true := by
  dsimp only [t93271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131298_ok,t131299_ok,t131300_ok,t131301_ok]
  decide +kernel
def t93270 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93270_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,7,0,2,3] [10] [] t93270 = true := by
  decide +kernel
def t93269 : CertTree := (.advance 5 7 t131297)
theorem t93269_ok : checkTreeNode 12 85 11 [1,0,6,9,0,4,7,0,8,2,3] [] [] t93269 = true := by
  dsimp only [t93269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131297_ok]
  decide +kernel
def t93268 : CertTree := (.conflictDup 6 8 8 11)
theorem t93268_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,7,8,10,2,3] [] [] t93268 = true := by
  decide +kernel
def t93267 : CertTree := (.conflictDup 3 5 5 8)
theorem t93267_ok : checkTreeNode 12 85 11 [1,0,6,10,9,4,7,8,0,2,3] [] [] t93267 = true := by
  decide +kernel
def t93266 : CertTree := (.conflictDup 0 2 5 7)
theorem t93266_ok : checkTreeNode 12 85 11 [1,10,6,0,9,4,7,8,0,2,3] [] [] t93266 = true := by
  decide +kernel
def t93265 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93265_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,7,8,0,2,3] [10] [] t93265 = true := by
  decide +kernel
def t93264 : CertTree := (.conflictDup 4 6 8 10)
theorem t93264_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,7,9,10,2,3] [] [] t93264 = true := by
  decide +kernel
def t93263 : CertTree := (.conflictDup 2 4 6 8)
theorem t93263_ok : checkTreeNode 12 85 11 [1,0,6,10,8,4,7,9,0,2,3] [] [] t93263 = true := by
  decide +kernel
def t93262 : CertTree := (.conflictDup 1 3 6 8)
theorem t93262_ok : checkTreeNode 12 85 11 [1,10,6,0,8,4,7,9,0,2,3] [] [] t93262 = true := by
  decide +kernel
def t93261 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93261_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,7,9,0,2,3] [10] [] t93261 = true := by
  decide +kernel
def t93260 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93260_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,7,9,10,2,3] [] [] t93260 = true := by
  decide +kernel
def t93259 : CertTree := (.conflictDup 2 4 4 6)
theorem t93259_ok : checkTreeNode 12 85 11 [1,0,6,8,10,4,7,9,0,2,3] [] [] t93259 = true := by
  decide +kernel
def t93258 : CertTree := (.conflictDup 1 3 6 8)
theorem t93258_ok : checkTreeNode 12 85 11 [1,10,6,8,0,4,7,9,0,2,3] [] [] t93258 = true := by
  decide +kernel
def t93257 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93257_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,7,9,0,2,3] [10] [] t93257 = true := by
  decide +kernel
def t93256 : CertTree := (.advance 5 7 t131296)
theorem t93256_ok : checkTreeNode 12 85 11 [1,9,6,8,0,4,7,0,0,2,3] [] [] t93256 = true := by
  dsimp only [t93256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131296_ok]
  decide +kernel
def t93255 : CertTree := (.conflictDup 0 3 8 11)
theorem t93255_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,7,0,10,2,3] [] [] t93255 = true := by
  decide +kernel
def t93254 : CertTree := (.advance 5 7 t131295)
theorem t93254_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,7,10,0,2,3] [] [] t93254 = true := by
  dsimp only [t93254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131295_ok]
  decide +kernel
def t93253 : CertTree := (.conflictDup 1 3 4 6)
theorem t93253_ok : checkTreeNode 12 85 11 [1,8,6,0,10,4,7,0,0,2,3] [] [] t93253 = true := by
  decide +kernel
def t93252 : CertTree := (.advance 5 7 t131294)
theorem t93252_ok : checkTreeNode 12 85 11 [1,8,6,10,0,4,7,0,0,2,3] [] [] t93252 = true := by
  dsimp only [t93252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131294_ok]
  decide +kernel
def t93251 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t93251_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,7,0,0,2,3] [10] [] t93251 = true := by
  decide +kernel
def t93250 : CertTree := (.conflictDup 4 7 7 10)
theorem t93250_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,9,8,10,2,3] [] [] t93250 = true := by
  decide +kernel
def t93249 : CertTree := (.conflictDup 3 5 6 8)
theorem t93249_ok : checkTreeNode 12 85 11 [1,0,6,10,7,4,9,8,0,2,3] [] [] t93249 = true := by
  decide +kernel
def t93248 : CertTree := (.conflictDup 0 3 6 8)
theorem t93248_ok : checkTreeNode 12 85 11 [1,10,6,0,7,4,9,8,0,2,3] [] [] t93248 = true := by
  decide +kernel
def t93247 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93247_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,9,8,0,2,3] [10] [] t93247 = true := by
  decide +kernel
def t93246 : CertTree := (.advance 4 6 t131293)
theorem t93246_ok : checkTreeNode 12 85 11 [1,9,6,0,7,4,0,8,0,2,3] [] [] t93246 = true := by
  dsimp only [t93246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131293_ok]
  decide +kernel
def t93245 : CertTree := (.conflictDup 5 7 8 10)
theorem t93245_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,8,9,10,2,3] [] [] t93245 = true := by
  decide +kernel
def t93244 : CertTree := (.conflictDup 3 5 6 8)
theorem t93244_ok : checkTreeNode 12 85 11 [1,0,6,10,7,4,8,9,0,2,3] [] [] t93244 = true := by
  decide +kernel
def t93243 : CertTree := (.conflictDup 0 3 6 8)
theorem t93243_ok : checkTreeNode 12 85 11 [1,10,6,0,7,4,8,9,0,2,3] [] [] t93243 = true := by
  decide +kernel
def t93242 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93242_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,8,9,0,2,3] [10] [] t93242 = true := by
  decide +kernel
def t93241 : CertTree := (.conflictDup 0 3 8 11)
theorem t93241_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,0,0,10,2,3] [] [] t93241 = true := by
  decide +kernel
def t93240 : CertTree := (.advance 4 6 t131292)
theorem t93240_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,0,10,0,2,3] [] [] t93240 = true := by
  dsimp only [t93240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131292_ok]
  decide +kernel
def t93239 : CertTree := (.conflictDup 1 3 5 7)
theorem t93239_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,10,0,0,2,3] [] [] t93239 = true := by
  decide +kernel
def t93238 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t93238_ok : checkTreeNode 12 85 11 [1,8,6,10,7,4,0,0,0,2,3] [] [] t93238 = true := by
  decide +kernel
def t93237 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t93237_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,0,0,0,2,3] [10] [] t93237 = true := by
  decide +kernel
def t93236 : CertTree := (.branch false t131288 [(4,t131289),(6,t131290),(8,t131291)])
theorem t93236_ok : checkTreeNode 12 85 11 [1,9,6,7,0,4,0,8,0,2,3] [] [] t93236 = true := by
  dsimp only [t93236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131288_ok,t131289_ok,t131290_ok,t131291_ok]
  decide +kernel
def t93235 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93235_ok : checkTreeNode 12 85 11 [1,0,6,7,0,4,8,10,9,2,3] [] [] t93235 = true := by
  decide +kernel
def t93234 : CertTree := (.conflictDup 4 6 8 11)
theorem t93234_ok : checkTreeNode 12 85 11 [1,0,6,7,10,4,8,0,9,2,3] [] [] t93234 = true := by
  decide +kernel
def t93233 : CertTree := (.conflictDup 0 2 8 10)
theorem t93233_ok : checkTreeNode 12 85 11 [1,10,6,7,0,4,8,0,9,2,3] [] [] t93233 = true := by
  decide +kernel
def t93232 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t93232_ok : checkTreeNode 12 85 11 [1,0,6,7,0,4,8,0,9,2,3] [10] [] t93232 = true := by
  decide +kernel
def t93231 : CertTree := (.conflictDup 5 7 8 10)
theorem t93231_ok : checkTreeNode 12 85 11 [1,0,6,7,0,4,8,9,10,2,3] [] [] t93231 = true := by
  decide +kernel
def t93230 : CertTree := (.conflictDup 3 5 6 8)
theorem t93230_ok : checkTreeNode 12 85 11 [1,0,6,7,10,4,8,9,0,2,3] [] [] t93230 = true := by
  decide +kernel
def t93229 : CertTree := (.conflictDup 0 3 6 8)
theorem t93229_ok : checkTreeNode 12 85 11 [1,10,6,7,0,4,8,9,0,2,3] [] [] t93229 = true := by
  decide +kernel
def t93228 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93228_ok : checkTreeNode 12 85 11 [1,0,6,7,0,4,8,9,0,2,3] [10] [] t93228 = true := by
  decide +kernel
def t93227 : CertTree := (.branch false t131284 [(4,t131285),(7,t131286),(8,t131287)])
theorem t93227_ok : checkTreeNode 12 85 11 [1,9,6,7,0,4,8,0,0,2,3] [] [] t93227 = true := by
  dsimp only [t93227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131284_ok,t131285_ok,t131286_ok,t131287_ok]
  decide +kernel
def t93226 : CertTree := (.conflictDup 0 3 8 11)
theorem t93226_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,0,0,10,2,3] [] [] t93226 = true := by
  decide +kernel
def t93225 : CertTree := (.branch false t131280 [(4,t131281),(6,t131282),(8,t131283)])
theorem t93225_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,0,10,0,2,3] [] [] t93225 = true := by
  dsimp only [t93225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131280_ok,t131281_ok,t131282_ok,t131283_ok]
  decide +kernel
def t93224 : CertTree := (.conflictDup 1 3 5 7)
theorem t93224_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,10,0,0,2,3] [] [] t93224 = true := by
  decide +kernel
def t93223 : CertTree := (.conflictDup 1 3 4 6)
theorem t93223_ok : checkTreeNode 12 85 11 [1,8,6,7,10,4,0,0,0,2,3] [] [] t93223 = true := by
  decide +kernel
def t93222 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t93222_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,0,0,0,2,3] [10] [] t93222 = true := by
  decide +kernel
def t93221 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t93221_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,0,9,10,2,3] [] [] t93221 = true := by
  decide +kernel
def t93220 : CertTree := (.conflictDup 0 3 5 7)
theorem t93220_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,10,9,0,2,3] [] [] t93220 = true := by
  decide +kernel
def t93219 : CertTree := (.conflictDup 0 3 4 6)
theorem t93219_ok : checkTreeNode 12 85 11 [1,7,6,0,10,4,0,9,0,2,3] [] [] t93219 = true := by
  decide +kernel
def t93218 : CertTree := (.branch false t131276 [(4,t131277),(6,t131278),(8,t131279)])
theorem t93218_ok : checkTreeNode 12 85 11 [1,7,6,10,0,4,0,9,0,2,3] [] [] t93218 = true := by
  dsimp only [t93218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131276_ok,t131277_ok,t131278_ok,t131279_ok]
  decide +kernel
def t93217 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93217_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,0,9,0,2,3] [10] [] t93217 = true := by
  decide +kernel
def t93216 : CertTree := (.conflictDup 2 4 8 11)
theorem t93216_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,0,0,10,2,3] [] [] t93216 = true := by
  decide +kernel
def t93215 : CertTree := (.branch false t131272 [(4,t131273),(6,t131274),(8,t131275)])
theorem t93215_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,0,10,0,2,3] [] [] t93215 = true := by
  dsimp only [t93215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131272_ok,t131273_ok,t131274_ok,t131275_ok]
  decide +kernel
def t93214 : CertTree := (.conflictDup 0 3 5 7)
theorem t93214_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,10,0,0,2,3] [] [] t93214 = true := by
  decide +kernel
def t93213 : CertTree := (.conflictDup 0 3 4 6)
theorem t93213_ok : checkTreeNode 12 85 11 [1,7,6,9,10,4,0,0,0,2,3] [] [] t93213 = true := by
  decide +kernel
def t93212 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t93212_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,0,0,0,2,3] [10] [] t93212 = true := by
  decide +kernel
def t56601 : CertTree := (.branch false t93289 [(1,t93290),(4,t93291),(6,t93292),(7,t93293)])
theorem t56601_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,0,7,2,3] [] [] t56601 = true := by
  dsimp only [t56601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93289_ok,t93290_ok,t93291_ok,t93292_ok,t93293_ok]
  decide +kernel
def t56600 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t56600_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,8,7,9,2,3] [] [] t56600 = true := by
  decide +kernel
def t56599 : CertTree := (.branch false t93285 [(1,t93286),(3,t93287),(8,t93288)])
theorem t56599_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,8,7,0,2,3] [] [] t56599 = true := by
  dsimp only [t56599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93285_ok,t93286_ok,t93287_ok,t93288_ok]
  decide +kernel
def t56598 : CertTree := (.conflictDup 2 4 6 8)
theorem t56598_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,8,7,0,2,3] [] [] t56598 = true := by
  decide +kernel
def t56597 : CertTree := (.conflictDup 1 3 6 8)
theorem t56597_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,8,7,0,2,3] [] [] t56597 = true := by
  decide +kernel
def t56596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56596_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,8,7,0,2,3] [9] [] t56596 = true := by
  decide +kernel
def t56595 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56595_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,7,9,2,3] [] [] t56595 = true := by
  decide +kernel
def t56594 : CertTree := (.branch false t93281 [(1,t93282),(3,t93283),(8,t93284)])
theorem t56594_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,9,7,0,2,3] [] [] t56594 = true := by
  dsimp only [t56594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93281_ok,t93282_ok,t93283_ok,t93284_ok]
  decide +kernel
def t56593 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56593_ok : checkTreeNode 12 85 10 [1,0,6,9,8,4,0,7,0,2,3] [] [] t56593 = true := by
  decide +kernel
def t56592 : CertTree := (.advance 0 2 t93280)
theorem t56592_ok : checkTreeNode 12 85 10 [1,9,6,0,8,4,0,7,0,2,3] [] [] t56592 = true := by
  dsimp only [t56592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93280_ok]
  decide +kernel
def t56591 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56591_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,7,0,2,3] [9] [] t56591 = true := by
  decide +kernel
def t56590 : CertTree := (.conflictDup 2 4 8 11)
theorem t56590_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,7,9,2,3] [] [] t56590 = true := by
  decide +kernel
def t56589 : CertTree := (.branch false t93276 [(1,t93277),(4,t93278),(8,t93279)])
theorem t56589_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,9,7,0,2,3] [] [] t56589 = true := by
  dsimp only [t56589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93276_ok,t93277_ok,t93278_ok,t93279_ok]
  decide +kernel
def t56588 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56588_ok : checkTreeNode 12 85 10 [1,0,6,8,9,4,0,7,0,2,3] [] [] t56588 = true := by
  decide +kernel
def t56587 : CertTree := (.advance 0 2 t93275)
theorem t56587_ok : checkTreeNode 12 85 10 [1,9,6,8,0,4,0,7,0,2,3] [] [] t56587 = true := by
  dsimp only [t56587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93275_ok]
  decide +kernel
def t56586 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56586_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,7,0,2,3] [9] [] t56586 = true := by
  decide +kernel
def t56585 : CertTree := (.branch false t93270 [(3,t93271),(4,t93272),(6,t93273),(8,t93274)])
theorem t56585_ok : checkTreeNode 12 85 10 [1,8,6,0,0,4,0,7,0,2,3] [] [] t56585 = true := by
  dsimp only [t56585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93270_ok,t93271_ok,t93272_ok,t93273_ok,t93274_ok]
  decide +kernel
def t56584 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t56584_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,7,9,8,2,3] [] [] t56584 = true := by
  decide +kernel
def t56583 : CertTree := (.conflictDup 4 6 8 11)
theorem t56583_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,7,0,8,2,3] [] [] t56583 = true := by
  decide +kernel
def t56582 : CertTree := (.advance 8 10 t93269)
theorem t56582_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,7,0,8,2,3] [] [] t56582 = true := by
  dsimp only [t56582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93269_ok]
  decide +kernel
def t56581 : CertTree := (.conflictDup 0 2 8 10)
theorem t56581_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,7,0,8,2,3] [] [] t56581 = true := by
  decide +kernel
def t56580 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t56580_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,7,0,8,2,3] [9] [] t56580 = true := by
  decide +kernel
def t56579 : CertTree := (.conflictDup 5 7 8 10)
theorem t56579_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,7,8,9,2,3] [] [] t56579 = true := by
  decide +kernel
def t56578 : CertTree := (.branch false t93265 [(1,t93266),(3,t93267),(8,t93268)])
theorem t56578_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,7,8,0,2,3] [] [] t56578 = true := by
  dsimp only [t56578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93265_ok,t93266_ok,t93267_ok,t93268_ok]
  decide +kernel
def t56577 : CertTree := (.conflictDup 2 4 6 8)
theorem t56577_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,7,8,0,2,3] [] [] t56577 = true := by
  decide +kernel
def t56576 : CertTree := (.conflictDup 1 3 6 8)
theorem t56576_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,7,8,0,2,3] [] [] t56576 = true := by
  decide +kernel
def t56575 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t56575_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,7,8,0,2,3] [9] [] t56575 = true := by
  decide +kernel
def t56574 : CertTree := (.conflictDup 5 7 8 10)
theorem t56574_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,7,0,9,2,3] [] [] t56574 = true := by
  decide +kernel
def t56573 : CertTree := (.branch false t93261 [(1,t93262),(3,t93263),(8,t93264)])
theorem t56573_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,7,9,0,2,3] [] [] t56573 = true := by
  dsimp only [t56573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93261_ok,t93262_ok,t93263_ok,t93264_ok]
  decide +kernel
def t56572 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56572_ok : checkTreeNode 12 85 10 [1,0,6,9,8,4,7,0,0,2,3] [] [] t56572 = true := by
  decide +kernel
def t56571 : CertTree := (.dual 10000 [(3333,p 0x5d12107162106),(3334,p 0x4210)] [])
theorem t56571_ok : checkTreeNode 12 85 10 [1,9,6,0,8,4,7,0,0,2,3] [] [] t56571 = true := by
  decide +kernel
def t56570 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56570_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,7,0,0,2,3] [9] [] t56570 = true := by
  decide +kernel
def t56569 : CertTree := (.conflictDup 2 4 8 11)
theorem t56569_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,7,0,9,2,3] [] [] t56569 = true := by
  decide +kernel
def t56568 : CertTree := (.branch false t93257 [(1,t93258),(4,t93259),(8,t93260)])
theorem t56568_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,7,9,0,2,3] [] [] t56568 = true := by
  dsimp only [t56568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93257_ok,t93258_ok,t93259_ok,t93260_ok]
  decide +kernel
def t56567 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56567_ok : checkTreeNode 12 85 10 [1,0,6,8,9,4,7,0,0,2,3] [] [] t56567 = true := by
  decide +kernel
def t56566 : CertTree := (.advance 0 2 t93256)
theorem t56566_ok : checkTreeNode 12 85 10 [1,9,6,8,0,4,7,0,0,2,3] [] [] t56566 = true := by
  dsimp only [t56566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93256_ok]
  decide +kernel
def t56565 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56565_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,7,0,0,2,3] [9] [] t56565 = true := by
  decide +kernel
def t56564 : CertTree := (.branch false t93251 [(3,t93252),(4,t93253),(7,t93254),(8,t93255)])
theorem t56564_ok : checkTreeNode 12 85 10 [1,8,6,0,0,4,7,0,0,2,3] [] [] t56564 = true := by
  dsimp only [t56564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93251_ok,t93252_ok,t93253_ok,t93254_ok,t93255_ok]
  decide +kernel
def t56563 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56563_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,9,8,2,3] [] [] t56563 = true := by
  decide +kernel
def t56562 : CertTree := (.conflictDup 5 7 8 11)
theorem t56562_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,9,0,8,2,3] [] [] t56562 = true := by
  decide +kernel
def t56561 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x111ce70a1082)] [])
theorem t56561_ok : checkTreeNode 12 85 10 [1,0,6,9,7,4,0,0,8,2,3] [] [] t56561 = true := by
  decide +kernel
def t56560 : CertTree := (.conflictDup 0 2 8 10)
theorem t56560_ok : checkTreeNode 12 85 10 [1,9,6,0,7,4,0,0,8,2,3] [] [] t56560 = true := by
  decide +kernel
def t56559 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t56559_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,0,8,2,3] [9] [] t56559 = true := by
  decide +kernel
def t56558 : CertTree := (.conflictDup 4 6 8 10)
theorem t56558_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,8,9,2,3] [] [] t56558 = true := by
  decide +kernel
def t56557 : CertTree := (.branch false t93247 [(1,t93248),(3,t93249),(8,t93250)])
theorem t56557_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,9,8,0,2,3] [] [] t56557 = true := by
  dsimp only [t56557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93247_ok,t93248_ok,t93249_ok,t93250_ok]
  decide +kernel
def t56556 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56556_ok : checkTreeNode 12 85 10 [1,0,6,9,7,4,0,8,0,2,3] [] [] t56556 = true := by
  decide +kernel
def t56555 : CertTree := (.advance 0 2 t93246)
theorem t56555_ok : checkTreeNode 12 85 10 [1,9,6,0,7,4,0,8,0,2,3] [] [] t56555 = true := by
  dsimp only [t56555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93246_ok]
  decide +kernel
def t56554 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56554_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,8,0,2,3] [9] [] t56554 = true := by
  decide +kernel
def t56553 : CertTree := (.conflictDup 4 6 8 10)
theorem t56553_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,8,0,9,2,3] [] [] t56553 = true := by
  decide +kernel
def t56552 : CertTree := (.branch false t93242 [(1,t93243),(3,t93244),(8,t93245)])
theorem t56552_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,8,9,0,2,3] [] [] t56552 = true := by
  dsimp only [t56552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93242_ok,t93243_ok,t93244_ok,t93245_ok]
  decide +kernel
def t56551 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56551_ok : checkTreeNode 12 85 10 [1,0,6,9,7,4,8,0,0,2,3] [] [] t56551 = true := by
  decide +kernel
def t56550 : CertTree := (.dual 10000 [(3333,p 0x5d12107162106),(3334,p 0x4210)] [])
theorem t56550_ok : checkTreeNode 12 85 10 [1,9,6,0,7,4,8,0,0,2,3] [] [] t56550 = true := by
  decide +kernel
def t56549 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56549_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,8,0,0,2,3] [9] [] t56549 = true := by
  decide +kernel
def t56548 : CertTree := (.branch false t93237 [(3,t93238),(6,t93239),(7,t93240),(8,t93241)])
theorem t56548_ok : checkTreeNode 12 85 10 [1,8,6,0,7,4,0,0,0,2,3] [] [] t56548 = true := by
  dsimp only [t56548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93237_ok,t93238_ok,t93239_ok,t93240_ok,t93241_ok]
  decide +kernel
def t56547 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t56547_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,0,8,9,2,3] [] [] t56547 = true := by
  decide +kernel
def t56546 : CertTree := (.conflictDup 2 4 5 7)
theorem t56546_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,9,8,0,2,3] [] [] t56546 = true := by
  decide +kernel
def t56545 : CertTree := (.conflictDup 2 4 4 6)
theorem t56545_ok : checkTreeNode 12 85 10 [1,0,6,7,9,4,0,8,0,2,3] [] [] t56545 = true := by
  decide +kernel
def t56544 : CertTree := (.advance 0 2 t93236)
theorem t56544_ok : checkTreeNode 12 85 10 [1,9,6,7,0,4,0,8,0,2,3] [] [] t56544 = true := by
  dsimp only [t56544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93236_ok]
  decide +kernel
def t56543 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56543_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,0,8,0,2,3] [9] [] t56543 = true := by
  decide +kernel
def t56542 : CertTree := (.branch false t93232 [(1,t93233),(4,t93234),(7,t93235)])
theorem t56542_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,8,0,9,2,3] [] [] t56542 = true := by
  dsimp only [t56542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93232_ok,t93233_ok,t93234_ok,t93235_ok]
  decide +kernel
def t56541 : CertTree := (.branch false t93228 [(1,t93229),(4,t93230),(8,t93231)])
theorem t56541_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,8,9,0,2,3] [] [] t56541 = true := by
  dsimp only [t56541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93228_ok,t93229_ok,t93230_ok,t93231_ok]
  decide +kernel
def t56540 : CertTree := (.conflictDup 2 4 4 6)
theorem t56540_ok : checkTreeNode 12 85 10 [1,0,6,7,9,4,8,0,0,2,3] [] [] t56540 = true := by
  decide +kernel
def t56539 : CertTree := (.advance 0 2 t93227)
theorem t56539_ok : checkTreeNode 12 85 10 [1,9,6,7,0,4,8,0,0,2,3] [] [] t56539 = true := by
  dsimp only [t56539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93227_ok]
  decide +kernel
def t56538 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56538_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,8,0,0,2,3] [9] [] t56538 = true := by
  decide +kernel
def t56537 : CertTree := (.branch false t93222 [(4,t93223),(6,t93224),(7,t93225),(8,t93226)])
theorem t56537_ok : checkTreeNode 12 85 10 [1,8,6,7,0,4,0,0,0,2,3] [] [] t56537 = true := by
  dsimp only [t56537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93222_ok,t93223_ok,t93224_ok,t93225_ok,t93226_ok]
  decide +kernel
def t56536 : CertTree := (.conflictDup 0 3 8 11)
theorem t56536_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,0,0,9,2,3] [] [] t56536 = true := by
  decide +kernel
def t56535 : CertTree := (.branch false t93217 [(3,t93218),(4,t93219),(6,t93220),(8,t93221)])
theorem t56535_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,0,9,0,2,3] [] [] t56535 = true := by
  dsimp only [t56535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93217_ok,t93218_ok,t93219_ok,t93220_ok,t93221_ok]
  decide +kernel
def t56534 : CertTree := (.conflictDup 1 3 5 7)
theorem t56534_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,9,0,0,2,3] [] [] t56534 = true := by
  decide +kernel
def t56533 : CertTree := (.conflictDup 1 3 4 6)
theorem t56533_ok : checkTreeNode 12 85 10 [1,7,6,0,9,4,0,0,0,2,3] [] [] t56533 = true := by
  decide +kernel
def t56532 : CertTree := (.branch false t93212 [(4,t93213),(6,t93214),(7,t93215),(8,t93216)])
theorem t56532_ok : checkTreeNode 12 85 10 [1,7,6,9,0,4,0,0,0,2,3] [] [] t56532 = true := by
  dsimp only [t56532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93212_ok,t93213_ok,t93214_ok,t93215_ok,t93216_ok]
  decide +kernel
def t56531 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t56531_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,0,0,0,2,3] [9] [] t56531 = true := by
  decide +kernel
def t30263 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t30263_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,8,7,2,3] [] [] t30263 = true := by
  decide +kernel
def t30262 : CertTree := (.conflictDup 5 7 8 11)
theorem t30262_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,8,0,7,2,3] [] [] t30262 = true := by
  decide +kernel
def t30261 : CertTree := (.conflictDup 4 6 8 11)
theorem t30261_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,0,0,7,2,3] [] [] t30261 = true := by
  decide +kernel
def t30260 : CertTree := (.advance 8 10 t56601)
theorem t30260_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,0,0,7,2,3] [] [] t30260 = true := by
  dsimp only [t30260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56601_ok]
  decide +kernel
def t30259 : CertTree := (.conflictDup 0 2 8 10)
theorem t30259_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,0,0,7,2,3] [] [] t30259 = true := by
  decide +kernel
def t30258 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t30258_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,0,7,2,3] [8] [] t30258 = true := by
  decide +kernel
def t30257 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t30257_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,7,8,2,3] [] [] t30257 = true := by
  decide +kernel
def t30256 : CertTree := (.branch false t56596 [(1,t56597),(3,t56598),(4,t56599),(8,t56600)])
theorem t30256_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,8,7,0,2,3] [] [] t30256 = true := by
  dsimp only [t30256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56596_ok,t56597_ok,t56598_ok,t56599_ok,t56600_ok]
  decide +kernel
def t30255 : CertTree := (.branch false t56591 [(1,t56592),(3,t56593),(6,t56594),(8,t56595)])
theorem t30255_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,0,7,0,2,3] [] [] t30255 = true := by
  dsimp only [t30255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56591_ok,t56592_ok,t56593_ok,t56594_ok,t56595_ok]
  decide +kernel
def t30254 : CertTree := (.branch false t56586 [(1,t56587),(4,t56588),(6,t56589),(8,t56590)])
theorem t30254_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,0,7,0,2,3] [] [] t30254 = true := by
  dsimp only [t30254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56586_ok,t56587_ok,t56588_ok,t56589_ok,t56590_ok]
  decide +kernel
def t30253 : CertTree := (.advance 0 2 t56585)
theorem t30253_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,0,7,0,2,3] [] [] t30253 = true := by
  dsimp only [t30253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56585_ok]
  decide +kernel
def t30252 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t30252_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,7,0,2,3] [8] [] t30252 = true := by
  decide +kernel
def t30251 : CertTree := (.branch false t56580 [(1,t56581),(3,t56582),(4,t56583),(7,t56584)])
theorem t30251_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,7,0,8,2,3] [] [] t30251 = true := by
  dsimp only [t30251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56580_ok,t56581_ok,t56582_ok,t56583_ok,t56584_ok]
  decide +kernel
def t30250 : CertTree := (.branch false t56575 [(1,t56576),(3,t56577),(4,t56578),(8,t56579)])
theorem t30250_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,7,8,0,2,3] [] [] t30250 = true := by
  dsimp only [t30250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56575_ok,t56576_ok,t56577_ok,t56578_ok,t56579_ok]
  decide +kernel
def t30249 : CertTree := (.branch false t56570 [(1,t56571),(3,t56572),(7,t56573),(8,t56574)])
theorem t30249_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,7,0,0,2,3] [] [] t30249 = true := by
  dsimp only [t30249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56570_ok,t56571_ok,t56572_ok,t56573_ok,t56574_ok]
  decide +kernel
def t30248 : CertTree := (.branch false t56565 [(1,t56566),(4,t56567),(7,t56568),(8,t56569)])
theorem t30248_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,7,0,0,2,3] [] [] t30248 = true := by
  dsimp only [t30248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56565_ok,t56566_ok,t56567_ok,t56568_ok,t56569_ok]
  decide +kernel
def t30247 : CertTree := (.advance 0 2 t56564)
theorem t30247_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,7,0,0,2,3] [] [] t30247 = true := by
  dsimp only [t30247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56564_ok]
  decide +kernel
def t30246 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t30246_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,7,0,0,2,3] [8] [] t30246 = true := by
  decide +kernel
def t30245 : CertTree := (.branch false t56559 [(1,t56560),(3,t56561),(6,t56562),(7,t56563)])
theorem t30245_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,0,0,8,2,3] [] [] t30245 = true := by
  dsimp only [t30245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56559_ok,t56560_ok,t56561_ok,t56562_ok,t56563_ok]
  decide +kernel
def t30244 : CertTree := (.branch false t56554 [(1,t56555),(3,t56556),(6,t56557),(8,t56558)])
theorem t30244_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,0,8,0,2,3] [] [] t30244 = true := by
  dsimp only [t30244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56554_ok,t56555_ok,t56556_ok,t56557_ok,t56558_ok]
  decide +kernel
def t30243 : CertTree := (.branch false t56549 [(1,t56550),(3,t56551),(7,t56552),(8,t56553)])
theorem t30243_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,8,0,0,2,3] [] [] t30243 = true := by
  dsimp only [t30243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56549_ok,t56550_ok,t56551_ok,t56552_ok,t56553_ok]
  decide +kernel
def t30242 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t30242_ok : checkTreeNode 12 85 9 [1,0,6,8,7,4,0,0,0,2,3] [] [] t30242 = true := by
  decide +kernel
def t30241 : CertTree := (.advance 0 2 t56548)
theorem t30241_ok : checkTreeNode 12 85 9 [1,8,6,0,7,4,0,0,0,2,3] [] [] t30241 = true := by
  dsimp only [t30241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56548_ok]
  decide +kernel
def t30240 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t30240_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,0,0,0,2,3] [8] [] t30240 = true := by
  decide +kernel
def t30239 : CertTree := (.conflictDup 2 4 8 11)
theorem t30239_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,0,0,8,2,3] [] [] t30239 = true := by
  decide +kernel
def t30238 : CertTree := (.branch false t56543 [(1,t56544),(4,t56545),(6,t56546),(8,t56547)])
theorem t30238_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,0,8,0,2,3] [] [] t30238 = true := by
  dsimp only [t30238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56543_ok,t56544_ok,t56545_ok,t56546_ok,t56547_ok]
  decide +kernel
def t30237 : CertTree := (.branch false t56538 [(1,t56539),(4,t56540),(7,t56541),(8,t56542)])
theorem t30237_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,8,0,0,2,3] [] [] t30237 = true := by
  dsimp only [t30237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56538_ok,t56539_ok,t56540_ok,t56541_ok,t56542_ok]
  decide +kernel
def t30236 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t30236_ok : checkTreeNode 12 85 9 [1,0,6,7,8,4,0,0,0,2,3] [] [] t30236 = true := by
  decide +kernel
def t30235 : CertTree := (.advance 0 2 t56537)
theorem t30235_ok : checkTreeNode 12 85 9 [1,8,6,7,0,4,0,0,0,2,3] [] [] t30235 = true := by
  dsimp only [t30235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56537_ok]
  decide +kernel
def t30234 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t30234_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,0,0,0,2,3] [8] [] t30234 = true := by
  decide +kernel
def t30233 : CertTree := (.branch false t56531 [(3,t56532),(4,t56533),(6,t56534),(7,t56535),(8,t56536)])
theorem t30233_ok : checkTreeNode 12 85 9 [1,7,6,0,0,4,0,0,0,2,3] [] [] t30233 = true := by
  dsimp only [t30233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56531_ok,t56532_ok,t56533_ok,t56534_ok,t56535_ok,t56536_ok]
  decide +kernel
def t15299 : CertTree := (.branch false t30258 [(1,t30259),(3,t30260),(4,t30261),(6,t30262),(7,t30263)])
theorem t15299_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,0,7,2,3] [] [] t15299 = true := by
  dsimp only [t15299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30258_ok,t30259_ok,t30260_ok,t30261_ok,t30262_ok,t30263_ok]
  decide +kernel
def t15298 : CertTree := (.branch false t30252 [(1,t30253),(3,t30254),(4,t30255),(6,t30256),(8,t30257)])
theorem t15298_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,7,0,2,3] [] [] t15298 = true := by
  dsimp only [t15298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30252_ok,t30253_ok,t30254_ok,t30255_ok,t30256_ok,t30257_ok]
  decide +kernel
def t15297 : CertTree := (.branch false t30246 [(1,t30247),(3,t30248),(4,t30249),(7,t30250),(8,t30251)])
theorem t15297_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,7,0,0,2,3] [] [] t15297 = true := by
  dsimp only [t15297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30246_ok,t30247_ok,t30248_ok,t30249_ok,t30250_ok,t30251_ok]
  decide +kernel
def t15296 : CertTree := (.branch false t30240 [(1,t30241),(3,t30242),(6,t30243),(7,t30244),(8,t30245)])
theorem t15296_ok : checkTreeNode 12 85 8 [1,0,6,0,7,4,0,0,0,2,3] [] [] t15296 = true := by
  dsimp only [t15296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30240_ok,t30241_ok,t30242_ok,t30243_ok,t30244_ok,t30245_ok]
  decide +kernel
def t15295 : CertTree := (.branch false t30234 [(1,t30235),(4,t30236),(6,t30237),(7,t30238),(8,t30239)])
theorem t15295_ok : checkTreeNode 12 85 8 [1,0,6,7,0,4,0,0,0,2,3] [] [] t15295 = true := by
  dsimp only [t15295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30234_ok,t30235_ok,t30236_ok,t30237_ok,t30238_ok,t30239_ok]
  decide +kernel
def t15294 : CertTree := (.advance 0 2 t30233)
theorem t15294_ok : checkTreeNode 12 85 8 [1,7,6,0,0,4,0,0,0,2,3] [] [] t15294 = true := by
  dsimp only [t15294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30233_ok]
  decide +kernel
def t15293 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t15293_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,0,0,2,3] [7] [] t15293 = true := by
  decide +kernel
def t7171 : CertTree := (.branch false t15293 [(1,t15294),(3,t15295),(4,t15296),(6,t15297),(7,t15298),(8,t15299)])
theorem t7171_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,0,0,2,3] [] [] t7171 = true := by
  dsimp only [t7171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15293_ok,t15294_ok,t15295_ok,t15296_ok,t15297_ok,t15298_ok,t15299_ok]
  decide +kernel
end Pure12L85
