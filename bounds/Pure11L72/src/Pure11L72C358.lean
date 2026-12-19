import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228401 : CertTree := (.conflictDup 3 5 8 10)
theorem t228401_ok : checkTreeNode 11 72 16 [3,5,4,15,1,10,7,6,14,2] [] [] t228401 = true := by
  decide +kernel
def t228400 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228400_ok : checkTreeNode 11 72 16 [3,5,4,0,1,10,7,6,14,2] [15] [] t228400 = true := by
  decide +kernel
def t225643 : CertTree := (.conflictDup 5 7 7 9)
theorem t225643_ok : checkTreeNode 11 72 15 [3,6,4,0,1,11,8,14,5,2] [] [] t225643 = true := by
  decide +kernel
def t225642 : CertTree := (.conflictDup 2 5 5 7)
theorem t225642_ok : checkTreeNode 11 72 15 [3,6,4,14,1,11,8,0,5,2] [] [] t225642 = true := by
  decide +kernel
def t225641 : CertTree := (.dual 4 [(1,p 0x152107162906)] [])
theorem t225641_ok : checkTreeNode 11 72 15 [3,6,4,0,1,11,8,0,5,2] [14] [] t225641 = true := by
  decide +kernel
def t225640 : CertTree := (.branch false t228400 [(3,t228401)])
theorem t225640_ok : checkTreeNode 11 72 15 [3,5,4,0,1,10,7,6,14,2] [] [] t225640 = true := by
  dsimp only [t225640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228400_ok,t228401_ok]
  decide +kernel
def t225639 : CertTree := (.conflictDup 1 4 5 8)
theorem t225639_ok : checkTreeNode 11 72 15 [3,5,4,14,1,10,7,6,0,2] [] [] t225639 = true := by
  decide +kernel
def t225638 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t225638_ok : checkTreeNode 11 72 15 [3,5,4,0,1,10,7,6,0,2] [14] [] t225638 = true := by
  decide +kernel
def t225637 : CertTree := (.conflictDup 5 7 8 10)
theorem t225637_ok : checkTreeNode 11 72 15 [3,5,4,0,1,10,6,7,14,2] [] [] t225637 = true := by
  decide +kernel
def t225636 : CertTree := (.conflictDup 1 4 5 8)
theorem t225636_ok : checkTreeNode 11 72 15 [3,5,4,14,1,10,6,7,0,2] [] [] t225636 = true := by
  decide +kernel
def t225635 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t225635_ok : checkTreeNode 11 72 15 [3,5,4,0,1,10,6,7,0,2] [14] [] t225635 = true := by
  decide +kernel
def t225634 : CertTree := (.conflictDup 4 7 7 9)
theorem t225634_ok : checkTreeNode 11 72 15 [3,5,4,0,1,6,14,10,11,2] [] [] t225634 = true := by
  decide +kernel
def t225633 : CertTree := (.conflictDup 1 4 7 10)
theorem t225633_ok : checkTreeNode 11 72 15 [3,5,4,14,1,6,0,10,11,2] [] [] t225633 = true := by
  decide +kernel
def t225632 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t225632_ok : checkTreeNode 11 72 15 [3,5,4,0,1,6,0,10,11,2] [14] [] t225632 = true := by
  decide +kernel
def t225631 : CertTree := (.conflictDup 3 5 8 10)
theorem t225631_ok : checkTreeNode 11 72 15 [3,5,4,14,1,6,11,10,13,2] [] [] t225631 = true := by
  decide +kernel
def t225630 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225630_ok : checkTreeNode 11 72 15 [3,5,4,0,1,6,11,10,13,2] [14] [] t225630 = true := by
  decide +kernel
def t225629 : CertTree := (.conflictDup 3 5 8 10)
theorem t225629_ok : checkTreeNode 11 72 15 [3,5,4,14,1,6,10,11,13,2] [] [] t225629 = true := by
  decide +kernel
def t225628 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225628_ok : checkTreeNode 11 72 15 [3,5,4,0,1,6,10,11,13,2] [14] [] t225628 = true := by
  decide +kernel
def t219958 : CertTree := (.branch false t225641 [(3,t225642),(7,t225643)])
theorem t219958_ok : checkTreeNode 11 72 14 [3,6,4,0,1,11,8,0,5,2] [] [] t219958 = true := by
  dsimp only [t219958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225641_ok,t225642_ok,t225643_ok]
  decide +kernel
def t219957 : CertTree := (.conflictDup 4 7 7 10)
theorem t219957_ok : checkTreeNode 11 72 14 [3,8,4,0,1,5,13,10,7,2] [] [] t219957 = true := by
  decide +kernel
def t219956 : CertTree := (.conflictDup 3 6 7 10)
theorem t219956_ok : checkTreeNode 11 72 14 [3,8,4,13,1,5,0,10,7,2] [] [] t219956 = true := by
  decide +kernel
def t219955 : CertTree := (.dual 3 [(1,p 0x1e39cc1ce5162106)] [])
theorem t219955_ok : checkTreeNode 11 72 14 [3,8,4,0,1,5,0,10,7,2] [13] [] t219955 = true := by
  decide +kernel
def t219954 : CertTree := (.branch false t225638 [(3,t225639),(8,t225640)])
theorem t219954_ok : checkTreeNode 11 72 14 [3,5,4,0,1,10,7,6,0,2] [] [] t219954 = true := by
  dsimp only [t219954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225638_ok,t225639_ok,t225640_ok]
  decide +kernel
def t219953 : CertTree := (.branch false t225635 [(3,t225636),(8,t225637)])
theorem t219953_ok : checkTreeNode 11 72 14 [3,5,4,0,1,10,6,7,0,2] [] [] t219953 = true := by
  dsimp only [t219953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225635_ok,t225636_ok,t225637_ok]
  decide +kernel
def t219952 : CertTree := (.branch false t225632 [(3,t225633),(6,t225634)])
theorem t219952_ok : checkTreeNode 11 72 14 [3,5,4,0,1,6,0,10,11,2] [] [] t219952 = true := by
  dsimp only [t219952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225632_ok,t225633_ok,t225634_ok]
  decide +kernel
def t219951 : CertTree := (.branch false t225630 [(3,t225631)])
theorem t219951_ok : checkTreeNode 11 72 14 [3,5,4,0,1,6,11,10,13,2] [] [] t219951 = true := by
  dsimp only [t219951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225630_ok,t225631_ok]
  decide +kernel
def t219950 : CertTree := (.conflictDup 2 4 5 7)
theorem t219950_ok : checkTreeNode 11 72 14 [3,5,4,13,1,6,11,10,0,2] [] [] t219950 = true := by
  decide +kernel
def t219949 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t219949_ok : checkTreeNode 11 72 14 [3,5,4,0,1,6,11,10,0,2] [13] [] t219949 = true := by
  decide +kernel
def t219948 : CertTree := (.branch false t225628 [(3,t225629)])
theorem t219948_ok : checkTreeNode 11 72 14 [3,5,4,0,1,6,10,11,13,2] [] [] t219948 = true := by
  dsimp only [t219948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225628_ok,t225629_ok]
  decide +kernel
def t219947 : CertTree := (.conflictDup 2 4 4 7)
theorem t219947_ok : checkTreeNode 11 72 14 [3,5,4,13,1,6,10,11,0,2] [] [] t219947 = true := by
  decide +kernel
def t219946 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219946_ok : checkTreeNode 11 72 14 [3,5,4,0,1,6,10,11,0,2] [13] [] t219946 = true := by
  decide +kernel
def t207033 : CertTree := (.conflictDup 0 3 4 6)
theorem t207033_ok : checkTreeNode 11 72 13 [3,6,4,0,1,12,8,11,5,2] [] [] t207033 = true := by
  decide +kernel
def t207032 : CertTree := (.conflictDup 2 4 7 9)
theorem t207032_ok : checkTreeNode 11 72 13 [3,6,4,12,1,0,8,11,5,2] [] [] t207032 = true := by
  decide +kernel
def t207031 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t207031_ok : checkTreeNode 11 72 13 [3,6,4,0,1,0,8,11,5,2] [12] [] t207031 = true := by
  decide +kernel
def t207030 : CertTree := (.advance 0 3 t219958)
theorem t207030_ok : checkTreeNode 11 72 13 [3,6,4,0,1,11,8,0,5,2] [] [] t207030 = true := by
  dsimp only [t207030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219958_ok]
  decide +kernel
def t207029 : CertTree := (.conflictDup 4 7 7 10)
theorem t207029_ok : checkTreeNode 11 72 13 [3,6,4,0,1,7,11,5,12,2] [] [] t207029 = true := by
  decide +kernel
def t207028 : CertTree := (.conflictDup 2 4 6 8)
theorem t207028_ok : checkTreeNode 11 72 13 [3,6,4,12,1,7,11,5,0,2] [] [] t207028 = true := by
  decide +kernel
def t207027 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207027_ok : checkTreeNode 11 72 13 [3,6,4,0,1,7,11,5,0,2] [12] [] t207027 = true := by
  decide +kernel
def t207026 : CertTree := (.branch false t219955 [(3,t219956),(6,t219957)])
theorem t207026_ok : checkTreeNode 11 72 13 [3,8,4,0,1,5,0,10,7,2] [] [] t207026 = true := by
  dsimp only [t207026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219955_ok,t219956_ok,t219957_ok]
  decide +kernel
def t207025 : CertTree := (.advance 6 8 t219954)
theorem t207025_ok : checkTreeNode 11 72 13 [3,5,4,0,1,10,7,6,0,2] [] [] t207025 = true := by
  dsimp only [t207025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219954_ok]
  decide +kernel
def t207024 : CertTree := (.advance 6 8 t219953)
theorem t207024_ok : checkTreeNode 11 72 13 [3,5,4,0,1,10,6,7,0,2] [] [] t207024 = true := by
  dsimp only [t207024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219953_ok]
  decide +kernel
def t207023 : CertTree := (.advance 8 10 t219952)
theorem t207023_ok : checkTreeNode 11 72 13 [3,5,4,0,1,6,0,10,11,2] [] [] t207023 = true := by
  dsimp only [t207023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219952_ok]
  decide +kernel
def t207022 : CertTree := (.branch false t219949 [(3,t219950),(8,t219951)])
theorem t207022_ok : checkTreeNode 11 72 13 [3,5,4,0,1,6,11,10,0,2] [] [] t207022 = true := by
  dsimp only [t207022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219949_ok,t219950_ok,t219951_ok]
  decide +kernel
def t207021 : CertTree := (.branch false t219946 [(3,t219947),(8,t219948)])
theorem t207021_ok : checkTreeNode 11 72 13 [3,5,4,0,1,6,10,11,0,2] [] [] t207021 = true := by
  dsimp only [t207021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219946_ok,t219947_ok,t219948_ok]
  decide +kernel
def t182474 : CertTree := (.conflictDup 5 7 7 10)
theorem t182474_ok : checkTreeNode 11 72 12 [3,0,4,8,1,11,6,10,5,2] [] [] t182474 = true := by
  decide +kernel
def t182473 : CertTree := (.conflictDup 1 3 7 9)
theorem t182473_ok : checkTreeNode 11 72 12 [3,11,4,8,1,0,6,10,5,2] [] [] t182473 = true := by
  decide +kernel
def t182472 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t182472_ok : checkTreeNode 11 72 12 [3,0,4,8,1,0,6,10,5,2] [11] [] t182472 = true := by
  decide +kernel
def t182471 : CertTree := (.branch false t207031 [(3,t207032),(5,t207033)])
theorem t182471_ok : checkTreeNode 11 72 12 [3,6,4,0,1,0,8,11,5,2] [] [] t182471 = true := by
  dsimp only [t182471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207031_ok,t207032_ok,t207033_ok]
  decide +kernel
def t182470 : CertTree := (.advance 4 6 t207030)
theorem t182470_ok : checkTreeNode 11 72 12 [3,6,4,0,1,11,8,0,5,2] [] [] t182470 = true := by
  dsimp only [t182470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207030_ok]
  decide +kernel
def t182469 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t182469_ok : checkTreeNode 11 72 12 [3,6,4,11,1,0,8,0,5,2] [] [] t182469 = true := by
  decide +kernel
def t182468 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t182468_ok : checkTreeNode 11 72 12 [3,6,4,0,1,0,8,0,5,2] [11] [] t182468 = true := by
  decide +kernel
def t182467 : CertTree := (.conflictDup 0 3 8 10)
theorem t182467_ok : checkTreeNode 11 72 12 [3,6,4,0,1,7,0,5,11,2] [] [] t182467 = true := by
  decide +kernel
def t182466 : CertTree := (.branch false t207027 [(3,t207028),(8,t207029)])
theorem t182466_ok : checkTreeNode 11 72 12 [3,6,4,0,1,7,11,5,0,2] [] [] t182466 = true := by
  dsimp only [t182466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207027_ok,t207028_ok,t207029_ok]
  decide +kernel
def t182465 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182465_ok : checkTreeNode 11 72 12 [3,6,4,11,1,7,0,5,0,2] [] [] t182465 = true := by
  decide +kernel
def t182464 : CertTree := (.dual 10000 [(667,p 0x54a4a0a90730839468a41852082902),(666,p 0x2a52504c739839ca2c520c2904),(1334,p 0xa4a439ce)] [])
theorem t182464_ok : checkTreeNode 11 72 12 [3,6,4,0,1,7,0,5,0,2] [11] [] t182464 = true := by
  decide +kernel
def t182463 : CertTree := (.conflictDup 3 6 7 9)
theorem t182463_ok : checkTreeNode 11 72 12 [3,0,4,11,1,5,8,10,7,2] [] [] t182463 = true := by
  decide +kernel
def t182462 : CertTree := (.conflictDup 0 3 6 8)
theorem t182462_ok : checkTreeNode 11 72 12 [3,11,4,0,1,5,8,10,7,2] [] [] t182462 = true := by
  decide +kernel
def t182461 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t182461_ok : checkTreeNode 11 72 12 [3,0,4,0,1,5,8,10,7,2] [11] [] t182461 = true := by
  decide +kernel
def t182460 : CertTree := (.advance 1 3 t207026)
theorem t182460_ok : checkTreeNode 11 72 12 [3,8,4,0,1,5,0,10,7,2] [] [] t182460 = true := by
  dsimp only [t182460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207026_ok]
  decide +kernel
def t182459 : CertTree := (.conflictDup 4 7 7 10)
theorem t182459_ok : checkTreeNode 11 72 12 [3,9,4,0,1,5,11,7,8,2] [] [] t182459 = true := by
  decide +kernel
def t182458 : CertTree := (.conflictDup 3 6 7 10)
theorem t182458_ok : checkTreeNode 11 72 12 [3,9,4,11,1,5,0,7,8,2] [] [] t182458 = true := by
  decide +kernel
def t182457 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t182457_ok : checkTreeNode 11 72 12 [3,9,4,0,1,5,0,7,8,2] [11] [] t182457 = true := by
  decide +kernel
def t182456 : CertTree := (.advance 0 3 t207025)
theorem t182456_ok : checkTreeNode 11 72 12 [3,5,4,0,1,10,7,6,0,2] [] [] t182456 = true := by
  dsimp only [t182456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207025_ok]
  decide +kernel
def t182455 : CertTree := (.advance 0 3 t207024)
theorem t182455_ok : checkTreeNode 11 72 12 [3,5,4,0,1,10,6,7,0,2] [] [] t182455 = true := by
  dsimp only [t182455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207024_ok]
  decide +kernel
def t182454 : CertTree := (.advance 0 3 t207023)
theorem t182454_ok : checkTreeNode 11 72 12 [3,5,4,0,1,6,0,10,11,2] [] [] t182454 = true := by
  dsimp only [t182454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207023_ok]
  decide +kernel
def t182453 : CertTree := (.advance 0 3 t207022)
theorem t182453_ok : checkTreeNode 11 72 12 [3,5,4,0,1,6,11,10,0,2] [] [] t182453 = true := by
  dsimp only [t182453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207022_ok]
  decide +kernel
def t182452 : CertTree := (.conflictDup 0 3 3 5)
theorem t182452_ok : checkTreeNode 11 72 12 [3,5,4,11,1,6,0,10,0,2] [] [] t182452 = true := by
  decide +kernel
def t182451 : CertTree := (.dual 10000 [(667,p 0x54a4a0a90730839468a41852082902),(666,p 0x2a52504c739839ca2c520c2904),(1334,p 0xa4a439ce)] [])
theorem t182451_ok : checkTreeNode 11 72 12 [3,5,4,0,1,6,0,10,0,2] [11] [] t182451 = true := by
  decide +kernel
def t182450 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t182450_ok : checkTreeNode 11 72 12 [3,5,4,0,1,6,10,0,11,2] [] [] t182450 = true := by
  decide +kernel
def t182449 : CertTree := (.advance 0 3 t207021)
theorem t182449_ok : checkTreeNode 11 72 12 [3,5,4,0,1,6,10,11,0,2] [] [] t182449 = true := by
  dsimp only [t182449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207021_ok]
  decide +kernel
def t182448 : CertTree := (.conflictDup 2 5 5 7)
theorem t182448_ok : checkTreeNode 11 72 12 [3,5,4,11,1,6,10,0,0,2] [] [] t182448 = true := by
  decide +kernel
def t182447 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t182447_ok : checkTreeNode 11 72 12 [3,5,4,0,1,6,10,0,0,2] [11] [] t182447 = true := by
  decide +kernel
def t149396 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t149396_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,10,6,5,2] [] [] t149396 = true := by
  decide +kernel
def t149395 : CertTree := (.conflictDup 3 5 7 9)
theorem t149395_ok : checkTreeNode 11 72 11 [3,0,4,10,1,8,0,6,5,2] [] [] t149395 = true := by
  decide +kernel
def t149394 : CertTree := (.conflictDup 0 2 7 10)
theorem t149394_ok : checkTreeNode 11 72 11 [3,10,4,0,1,8,0,6,5,2] [] [] t149394 = true := by
  decide +kernel
def t149393 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149393_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,0,6,5,2] [10] [] t149393 = true := by
  decide +kernel
def t149392 : CertTree := (.conflictDup 4 7 7 9)
theorem t149392_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,6,10,5,2] [] [] t149392 = true := by
  decide +kernel
def t149391 : CertTree := (.conflictDup 2 4 5 7)
theorem t149391_ok : checkTreeNode 11 72 11 [3,0,4,10,1,8,6,0,5,2] [] [] t149391 = true := by
  decide +kernel
def t149390 : CertTree := (.conflictDup 1 3 5 7)
theorem t149390_ok : checkTreeNode 11 72 11 [3,10,4,0,1,8,6,0,5,2] [] [] t149390 = true := by
  decide +kernel
def t149389 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t149389_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,6,0,5,2] [10] [] t149389 = true := by
  decide +kernel
def t149388 : CertTree := (.branch false t182472 [(1,t182473),(5,t182474)])
theorem t149388_ok : checkTreeNode 11 72 11 [3,0,4,8,1,0,6,10,5,2] [] [] t149388 = true := by
  dsimp only [t149388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182472_ok,t182473_ok,t182474_ok]
  decide +kernel
def t149387 : CertTree := (.dual 10001 [(455,p 0xa94838a418520a21041a3082),(681,p 0x152907162882)] [])
theorem t149387_ok : checkTreeNode 11 72 11 [3,0,4,8,1,10,6,0,5,2] [] [] t149387 = true := by
  decide +kernel
def t149386 : CertTree := (.conflictDup 0 2 2 5)
theorem t149386_ok : checkTreeNode 11 72 11 [3,10,4,8,1,0,6,0,5,2] [] [] t149386 = true := by
  decide +kernel
def t149385 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149385_ok : checkTreeNode 11 72 11 [3,0,4,8,1,0,6,0,5,2] [10] [] t149385 = true := by
  decide +kernel
def t149384 : CertTree := (.branch false t182468 [(3,t182469),(5,t182470),(7,t182471)])
theorem t149384_ok : checkTreeNode 11 72 11 [3,6,4,0,1,0,8,0,5,2] [] [] t149384 = true := by
  dsimp only [t149384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182468_ok,t182469_ok,t182470_ok,t182471_ok]
  decide +kernel
def t149383 : CertTree := (.branch false t182464 [(3,t182465),(6,t182466),(8,t182467)])
theorem t149383_ok : checkTreeNode 11 72 11 [3,6,4,0,1,7,0,5,0,2] [] [] t149383 = true := by
  dsimp only [t149383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182464_ok,t182465_ok,t182466_ok,t182467_ok]
  decide +kernel
def t149382 : CertTree := (.conflictDup 5 7 7 9)
theorem t149382_ok : checkTreeNode 11 72 11 [3,0,4,0,1,5,10,8,7,2] [] [] t149382 = true := by
  decide +kernel
def t149381 : CertTree := (.conflictDup 2 5 7 9)
theorem t149381_ok : checkTreeNode 11 72 11 [3,0,4,10,1,5,0,8,7,2] [] [] t149381 = true := by
  decide +kernel
def t149380 : CertTree := (.conflictDup 0 3 7 10)
theorem t149380_ok : checkTreeNode 11 72 11 [3,10,4,0,1,5,0,8,7,2] [] [] t149380 = true := by
  decide +kernel
def t149379 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t149379_ok : checkTreeNode 11 72 11 [3,0,4,0,1,5,0,8,7,2] [10] [] t149379 = true := by
  decide +kernel
def t149378 : CertTree := (.branch false t182461 [(1,t182462),(3,t182463)])
theorem t149378_ok : checkTreeNode 11 72 11 [3,0,4,0,1,5,8,10,7,2] [] [] t149378 = true := by
  dsimp only [t149378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182461_ok,t182462_ok,t182463_ok]
  decide +kernel
def t149377 : CertTree := (.conflictDup 2 4 4 7)
theorem t149377_ok : checkTreeNode 11 72 11 [3,0,4,10,1,5,8,0,7,2] [] [] t149377 = true := by
  decide +kernel
def t149376 : CertTree := (.conflictDup 0 2 5 7)
theorem t149376_ok : checkTreeNode 11 72 11 [3,10,4,0,1,5,8,0,7,2] [] [] t149376 = true := by
  decide +kernel
def t149375 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149375_ok : checkTreeNode 11 72 11 [3,0,4,0,1,5,8,0,7,2] [10] [] t149375 = true := by
  decide +kernel
def t149374 : CertTree := (.advance 0 2 t182460)
theorem t149374_ok : checkTreeNode 11 72 11 [3,8,4,0,1,5,0,10,7,2] [] [] t149374 = true := by
  dsimp only [t149374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182460_ok]
  decide +kernel
def t149373 : CertTree := (.conflictDup 0 3 5 7)
theorem t149373_ok : checkTreeNode 11 72 11 [3,8,4,0,1,5,10,0,7,2] [] [] t149373 = true := by
  decide +kernel
def t149372 : CertTree := (.conflictDup 0 2 3 5)
theorem t149372_ok : checkTreeNode 11 72 11 [3,8,4,10,1,5,0,0,7,2] [] [] t149372 = true := by
  decide +kernel
def t149371 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t149371_ok : checkTreeNode 11 72 11 [3,8,4,0,1,5,0,0,7,2] [10] [] t149371 = true := by
  decide +kernel
def t149370 : CertTree := (.branch false t182457 [(3,t182458),(6,t182459)])
theorem t149370_ok : checkTreeNode 11 72 11 [3,9,4,0,1,5,0,7,8,2] [] [] t149370 = true := by
  dsimp only [t149370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182457_ok,t182458_ok,t182459_ok]
  decide +kernel
def t149369 : CertTree := (.conflictDup 0 3 8 10)
theorem t149369_ok : checkTreeNode 11 72 11 [3,5,4,0,1,0,7,6,10,2] [] [] t149369 = true := by
  decide +kernel
def t149368 : CertTree := (.advance 4 6 t182456)
theorem t149368_ok : checkTreeNode 11 72 11 [3,5,4,0,1,10,7,6,0,2] [] [] t149368 = true := by
  dsimp only [t149368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182456_ok]
  decide +kernel
def t149367 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t149367_ok : checkTreeNode 11 72 11 [3,5,4,10,1,0,7,6,0,2] [] [] t149367 = true := by
  decide +kernel
def t149366 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149366_ok : checkTreeNode 11 72 11 [3,5,4,0,1,0,7,6,0,2] [10] [] t149366 = true := by
  decide +kernel
def t149365 : CertTree := (.conflictDup 0 3 8 10)
theorem t149365_ok : checkTreeNode 11 72 11 [3,5,4,0,1,0,6,7,10,2] [] [] t149365 = true := by
  decide +kernel
def t149364 : CertTree := (.advance 4 6 t182455)
theorem t149364_ok : checkTreeNode 11 72 11 [3,5,4,0,1,10,6,7,0,2] [] [] t149364 = true := by
  dsimp only [t149364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182455_ok]
  decide +kernel
def t149363 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t149363_ok : checkTreeNode 11 72 11 [3,5,4,10,1,0,6,7,0,2] [] [] t149363 = true := by
  decide +kernel
def t149362 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149362_ok : checkTreeNode 11 72 11 [3,5,4,0,1,0,6,7,0,2] [10] [] t149362 = true := by
  decide +kernel
def t149361 : CertTree := (.conflictDup 0 3 8 10)
theorem t149361_ok : checkTreeNode 11 72 11 [3,5,4,0,1,6,0,0,10,2] [] [] t149361 = true := by
  decide +kernel
def t149360 : CertTree := (.branch false t182451 [(3,t182452),(6,t182453),(8,t182454)])
theorem t149360_ok : checkTreeNode 11 72 11 [3,5,4,0,1,6,0,10,0,2] [] [] t149360 = true := by
  dsimp only [t149360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182451_ok,t182452_ok,t182453_ok,t182454_ok]
  decide +kernel
def t149359 : CertTree := (.branch false t182447 [(3,t182448),(7,t182449),(8,t182450)])
theorem t149359_ok : checkTreeNode 11 72 11 [3,5,4,0,1,6,10,0,0,2] [] [] t149359 = true := by
  dsimp only [t149359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182447_ok,t182448_ok,t182449_ok,t182450_ok]
  decide +kernel
def t149358 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t149358_ok : checkTreeNode 11 72 11 [3,5,4,10,1,6,0,0,0,2] [] [] t149358 = true := by
  decide +kernel
def t149357 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t149357_ok : checkTreeNode 11 72 11 [3,5,4,0,1,6,0,0,0,2] [10] [] t149357 = true := by
  decide +kernel
def t110217 : CertTree := (.branch false t149393 [(1,t149394),(3,t149395),(6,t149396)])
theorem t110217_ok : checkTreeNode 11 72 10 [3,0,4,0,1,8,0,6,5,2] [] [] t110217 = true := by
  dsimp only [t110217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149393_ok,t149394_ok,t149395_ok,t149396_ok]
  decide +kernel
def t110216 : CertTree := (.branch false t149389 [(1,t149390),(3,t149391),(7,t149392)])
theorem t110216_ok : checkTreeNode 11 72 10 [3,0,4,0,1,8,6,0,5,2] [] [] t110216 = true := by
  dsimp only [t110216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149389_ok,t149390_ok,t149391_ok,t149392_ok]
  decide +kernel
def t110215 : CertTree := (.branch false t149385 [(1,t149386),(5,t149387),(7,t149388)])
theorem t110215_ok : checkTreeNode 11 72 10 [3,0,4,8,1,0,6,0,5,2] [] [] t110215 = true := by
  dsimp only [t110215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149385_ok,t149386_ok,t149387_ok,t149388_ok]
  decide +kernel
def t110214 : CertTree := (.conflictDup 0 3 6 8)
theorem t110214_ok : checkTreeNode 11 72 10 [3,8,4,0,1,0,6,9,5,2] [] [] t110214 = true := by
  decide +kernel
def t110213 : CertTree := (.conflictDup 0 3 5 7)
theorem t110213_ok : checkTreeNode 11 72 10 [3,8,4,0,1,9,6,0,5,2] [] [] t110213 = true := by
  decide +kernel
def t110212 : CertTree := (.dual 10002 [(952,p 0x54a41c78e62873103186),(477,p 0x2a520e3c73143188),(476,p 0x29081a318a)] [])
theorem t110212_ok : checkTreeNode 11 72 10 [3,8,4,9,1,0,6,0,5,2] [] [] t110212 = true := by
  decide +kernel
def t110211 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t110211_ok : checkTreeNode 11 72 10 [3,8,4,0,1,0,6,0,5,2] [9] [] t110211 = true := by
  decide +kernel
def t110210 : CertTree := (.advance 1 3 t149384)
theorem t110210_ok : checkTreeNode 11 72 10 [3,6,4,0,1,0,8,0,5,2] [] [] t110210 = true := by
  dsimp only [t110210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149384_ok]
  decide +kernel
def t110209 : CertTree := (.conflictDup 5 7 7 10)
theorem t110209_ok : checkTreeNode 11 72 10 [3,0,4,0,1,6,9,5,8,2] [] [] t110209 = true := by
  decide +kernel
def t110208 : CertTree := (.conflictDup 3 5 8 10)
theorem t110208_ok : checkTreeNode 11 72 10 [3,0,4,9,1,6,0,5,8,2] [] [] t110208 = true := by
  decide +kernel
def t110207 : CertTree := (.conflictDup 1 3 7 9)
theorem t110207_ok : checkTreeNode 11 72 10 [3,9,4,0,1,6,0,5,8,2] [] [] t110207 = true := by
  decide +kernel
def t110206 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110206_ok : checkTreeNode 11 72 10 [3,0,4,0,1,6,0,5,8,2] [9] [] t110206 = true := by
  decide +kernel
def t110205 : CertTree := (.conflictDup 0 2 8 10)
theorem t110205_ok : checkTreeNode 11 72 10 [3,8,4,0,1,6,0,5,9,2] [] [] t110205 = true := by
  decide +kernel
def t110204 : CertTree := (.conflictDup 0 3 5 7)
theorem t110204_ok : checkTreeNode 11 72 10 [3,8,4,0,1,6,9,5,0,2] [] [] t110204 = true := by
  decide +kernel
def t110203 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t110203_ok : checkTreeNode 11 72 10 [3,8,4,9,1,6,0,5,0,2] [] [] t110203 = true := by
  decide +kernel
def t110202 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110202_ok : checkTreeNode 11 72 10 [3,8,4,0,1,6,0,5,0,2] [9] [] t110202 = true := by
  decide +kernel
def t110201 : CertTree := (.advance 1 3 t149383)
theorem t110201_ok : checkTreeNode 11 72 10 [3,6,4,0,1,7,0,5,0,2] [] [] t110201 = true := by
  dsimp only [t110201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149383_ok]
  decide +kernel
def t110200 : CertTree := (.conflictDup 0 3 6 8)
theorem t110200_ok : checkTreeNode 11 72 10 [3,7,4,0,1,0,5,9,6,2] [] [] t110200 = true := by
  decide +kernel
def t110199 : CertTree := (.conflictDup 0 3 5 7)
theorem t110199_ok : checkTreeNode 11 72 10 [3,7,4,0,1,9,5,0,6,2] [] [] t110199 = true := by
  decide +kernel
def t110198 : CertTree := (.conflictDup 0 2 3 5)
theorem t110198_ok : checkTreeNode 11 72 10 [3,7,4,9,1,0,5,0,6,2] [] [] t110198 = true := by
  decide +kernel
def t110197 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t110197_ok : checkTreeNode 11 72 10 [3,7,4,0,1,0,5,0,6,2] [9] [] t110197 = true := by
  decide +kernel
def t110196 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t110196_ok : checkTreeNode 11 72 10 [3,0,4,0,1,6,5,9,8,2] [] [] t110196 = true := by
  decide +kernel
def t110195 : CertTree := (.conflictDup 3 5 8 10)
theorem t110195_ok : checkTreeNode 11 72 10 [3,0,4,9,1,6,5,0,8,2] [] [] t110195 = true := by
  decide +kernel
def t110194 : CertTree := (.conflictDup 0 2 4 7)
theorem t110194_ok : checkTreeNode 11 72 10 [3,9,4,0,1,6,5,0,8,2] [] [] t110194 = true := by
  decide +kernel
def t110193 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t110193_ok : checkTreeNode 11 72 10 [3,0,4,0,1,6,5,0,8,2] [9] [] t110193 = true := by
  decide +kernel
def t110192 : CertTree := (.branch false t149379 [(1,t149380),(3,t149381),(6,t149382)])
theorem t110192_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,0,8,7,2] [] [] t110192 = true := by
  dsimp only [t110192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149379_ok,t149380_ok,t149381_ok,t149382_ok]
  decide +kernel
def t110191 : CertTree := (.branch false t149375 [(1,t149376),(3,t149377),(7,t149378)])
theorem t110191_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,8,0,7,2] [] [] t110191 = true := by
  dsimp only [t110191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149375_ok,t149376_ok,t149377_ok,t149378_ok]
  decide +kernel
def t110190 : CertTree := (.branch false t149371 [(3,t149372),(6,t149373),(7,t149374)])
theorem t110190_ok : checkTreeNode 11 72 10 [3,8,4,0,1,5,0,0,7,2] [] [] t110190 = true := by
  dsimp only [t110190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149371_ok,t149372_ok,t149373_ok,t149374_ok]
  decide +kernel
def t110189 : CertTree := (.conflictDup 4 7 7 9)
theorem t110189_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,9,7,8,2] [] [] t110189 = true := by
  decide +kernel
def t110188 : CertTree := (.conflictDup 3 5 8 10)
theorem t110188_ok : checkTreeNode 11 72 10 [3,0,4,9,1,5,0,7,8,2] [] [] t110188 = true := by
  decide +kernel
def t110187 : CertTree := (.advance 8 10 t149370)
theorem t110187_ok : checkTreeNode 11 72 10 [3,9,4,0,1,5,0,7,8,2] [] [] t110187 = true := by
  dsimp only [t110187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149370_ok]
  decide +kernel
def t110186 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110186_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,0,7,8,2] [9] [] t110186 = true := by
  decide +kernel
def t110185 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t110185_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,8,7,9,2] [] [] t110185 = true := by
  decide +kernel
def t110184 : CertTree := (.conflictDup 3 6 6 8)
theorem t110184_ok : checkTreeNode 11 72 10 [3,0,4,9,1,5,8,7,0,2] [] [] t110184 = true := by
  decide +kernel
def t110183 : CertTree := (.conflictDup 1 3 5 7)
theorem t110183_ok : checkTreeNode 11 72 10 [3,9,4,0,1,5,8,7,0,2] [] [] t110183 = true := by
  decide +kernel
def t110182 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t110182_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,8,7,0,2] [9] [] t110182 = true := by
  decide +kernel
def t110181 : CertTree := (.conflictDup 0 2 8 10)
theorem t110181_ok : checkTreeNode 11 72 10 [3,8,4,0,1,5,0,7,9,2] [] [] t110181 = true := by
  decide +kernel
def t110180 : CertTree := (.conflictDup 0 3 4 7)
theorem t110180_ok : checkTreeNode 11 72 10 [3,8,4,0,1,5,9,7,0,2] [] [] t110180 = true := by
  decide +kernel
def t110179 : CertTree := (.conflictDup 0 3 3 6)
theorem t110179_ok : checkTreeNode 11 72 10 [3,8,4,9,1,5,0,7,0,2] [] [] t110179 = true := by
  decide +kernel
def t110178 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110178_ok : checkTreeNode 11 72 10 [3,8,4,0,1,5,0,7,0,2] [9] [] t110178 = true := by
  decide +kernel
def t110177 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t110177_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,7,9,8,2] [] [] t110177 = true := by
  decide +kernel
def t110176 : CertTree := (.conflictDup 3 5 8 10)
theorem t110176_ok : checkTreeNode 11 72 10 [3,0,4,9,1,5,7,0,8,2] [] [] t110176 = true := by
  decide +kernel
def t110175 : CertTree := (.conflictDup 0 2 5 7)
theorem t110175_ok : checkTreeNode 11 72 10 [3,9,4,0,1,5,7,0,8,2] [] [] t110175 = true := by
  decide +kernel
def t110174 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t110174_ok : checkTreeNode 11 72 10 [3,0,4,0,1,5,7,0,8,2] [9] [] t110174 = true := by
  decide +kernel
def t110173 : CertTree := (.conflictDup 1 3 8 10)
theorem t110173_ok : checkTreeNode 11 72 10 [3,7,4,0,1,5,0,8,9,2] [] [] t110173 = true := by
  decide +kernel
def t110172 : CertTree := (.conflictDup 0 3 5 7)
theorem t110172_ok : checkTreeNode 11 72 10 [3,7,4,0,1,5,9,8,0,2] [] [] t110172 = true := by
  decide +kernel
def t110171 : CertTree := (.conflictDup 0 2 3 5)
theorem t110171_ok : checkTreeNode 11 72 10 [3,7,4,9,1,5,0,8,0,2] [] [] t110171 = true := by
  decide +kernel
def t110170 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110170_ok : checkTreeNode 11 72 10 [3,7,4,0,1,5,0,8,0,2] [9] [] t110170 = true := by
  decide +kernel
def t110169 : CertTree := (.branch false t149366 [(3,t149367),(5,t149368),(8,t149369)])
theorem t110169_ok : checkTreeNode 11 72 10 [3,5,4,0,1,0,7,6,0,2] [] [] t110169 = true := by
  dsimp only [t110169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149366_ok,t149367_ok,t149368_ok,t149369_ok]
  decide +kernel
def t110168 : CertTree := (.branch false t149362 [(3,t149363),(5,t149364),(8,t149365)])
theorem t110168_ok : checkTreeNode 11 72 10 [3,5,4,0,1,0,6,7,0,2] [] [] t110168 = true := by
  dsimp only [t110168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149362_ok,t149363_ok,t149364_ok,t149365_ok]
  decide +kernel
def t110167 : CertTree := (.branch false t149357 [(3,t149358),(6,t149359),(7,t149360),(8,t149361)])
theorem t110167_ok : checkTreeNode 11 72 10 [3,5,4,0,1,6,0,0,0,2] [] [] t110167 = true := by
  dsimp only [t110167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149357_ok,t149358_ok,t149359_ok,t149360_ok,t149361_ok]
  decide +kernel
def t70544 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70544_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,8,6,5,2] [] [] t70544 = true := by
  decide +kernel
def t70543 : CertTree := (.advance 4 6 t110217)
theorem t70543_ok : checkTreeNode 11 72 9 [3,0,4,0,1,8,0,6,5,2] [] [] t70543 = true := by
  dsimp only [t70543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110217_ok]
  decide +kernel
def t70542 : CertTree := (.conflictDup 2 5 7 10)
theorem t70542_ok : checkTreeNode 11 72 9 [3,0,4,8,1,0,0,6,5,2] [] [] t70542 = true := by
  decide +kernel
def t70541 : CertTree := (.conflictDup 0 2 7 9)
theorem t70541_ok : checkTreeNode 11 72 9 [3,8,4,0,1,0,0,6,5,2] [] [] t70541 = true := by
  decide +kernel
def t70540 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70540_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,0,6,5,2] [8] [] t70540 = true := by
  decide +kernel
def t70539 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70539_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,6,8,5,2] [] [] t70539 = true := by
  decide +kernel
def t70538 : CertTree := (.advance 4 6 t110216)
theorem t70538_ok : checkTreeNode 11 72 9 [3,0,4,0,1,8,6,0,5,2] [] [] t70538 = true := by
  dsimp only [t70538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110216_ok]
  decide +kernel
def t70537 : CertTree := (.advance 3 5 t110215)
theorem t70537_ok : checkTreeNode 11 72 9 [3,0,4,8,1,0,6,0,5,2] [] [] t70537 = true := by
  dsimp only [t70537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110215_ok]
  decide +kernel
def t70536 : CertTree := (.branch false t110211 [(3,t110212),(5,t110213),(7,t110214)])
theorem t70536_ok : checkTreeNode 11 72 9 [3,8,4,0,1,0,6,0,5,2] [] [] t70536 = true := by
  dsimp only [t70536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110211_ok,t110212_ok,t110213_ok,t110214_ok]
  decide +kernel
def t70535 : CertTree := (.dual 10000 [(769,p 0x54a41ca90628f1883162882),(385,p 0x54a41c78e628b14830e1882)] [])
theorem t70535_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,6,0,5,2] [8] [] t70535 = true := by
  decide +kernel
def t70534 : CertTree := (.conflictDup 0 3 7 9)
theorem t70534_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,0,8,5,2] [] [] t70534 = true := by
  decide +kernel
def t70533 : CertTree := (.advance 0 2 t110210)
theorem t70533_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,8,0,5,2] [] [] t70533 = true := by
  dsimp only [t70533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110210_ok]
  decide +kernel
def t70532 : CertTree := (.conflictDup 0 2 4 6)
theorem t70532_ok : checkTreeNode 11 72 9 [3,6,4,0,1,8,0,0,5,2] [] [] t70532 = true := by
  decide +kernel
def t70531 : CertTree := (.conflictDup 0 2 3 5)
theorem t70531_ok : checkTreeNode 11 72 9 [3,6,4,8,1,0,0,0,5,2] [] [] t70531 = true := by
  decide +kernel
def t70530 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t70530_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,0,0,5,2] [8] [] t70530 = true := by
  decide +kernel
def t70529 : CertTree := (.branch false t110206 [(1,t110207),(3,t110208),(6,t110209)])
theorem t70529_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,0,5,8,2] [] [] t70529 = true := by
  dsimp only [t70529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110206_ok,t110207_ok,t110208_ok,t110209_ok]
  decide +kernel
def t70528 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70528_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,8,5,0,2] [] [] t70528 = true := by
  decide +kernel
def t70527 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t70527_ok : checkTreeNode 11 72 9 [3,0,4,8,1,6,0,5,0,2] [] [] t70527 = true := by
  decide +kernel
def t70526 : CertTree := (.branch false t110202 [(3,t110203),(6,t110204),(8,t110205)])
theorem t70526_ok : checkTreeNode 11 72 9 [3,8,4,0,1,6,0,5,0,2] [] [] t70526 = true := by
  dsimp only [t70526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110202_ok,t110203_ok,t110204_ok,t110205_ok]
  decide +kernel
def t70525 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70525_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,0,5,0,2] [8] [] t70525 = true := by
  decide +kernel
def t70524 : CertTree := (.conflictDup 1 3 8 10)
theorem t70524_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,7,5,8,2] [] [] t70524 = true := by
  decide +kernel
def t70523 : CertTree := (.conflictDup 0 2 4 6)
theorem t70523_ok : checkTreeNode 11 72 9 [3,6,4,0,1,8,7,5,0,2] [] [] t70523 = true := by
  decide +kernel
def t70522 : CertTree := (.conflictDup 2 4 6 8)
theorem t70522_ok : checkTreeNode 11 72 9 [3,6,4,8,1,0,7,5,0,2] [] [] t70522 = true := by
  decide +kernel
def t70521 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t70521_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,7,5,0,2] [8] [] t70521 = true := by
  decide +kernel
def t70520 : CertTree := (.advance 0 2 t110201)
theorem t70520_ok : checkTreeNode 11 72 9 [3,6,4,0,1,7,0,5,0,2] [] [] t70520 = true := by
  dsimp only [t70520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110201_ok]
  decide +kernel
def t70519 : CertTree := (.branch false t110197 [(3,t110198),(5,t110199),(7,t110200)])
theorem t70519_ok : checkTreeNode 11 72 9 [3,7,4,0,1,0,5,0,6,2] [] [] t70519 = true := by
  dsimp only [t70519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110197_ok,t110198_ok,t110199_ok,t110200_ok]
  decide +kernel
def t70518 : CertTree := (.branch false t110193 [(1,t110194),(3,t110195),(7,t110196)])
theorem t70518_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,5,0,8,2] [] [] t70518 = true := by
  dsimp only [t70518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110193_ok,t110194_ok,t110195_ok,t110196_ok]
  decide +kernel
def t70517 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t70517_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,5,8,0,2] [] [] t70517 = true := by
  decide +kernel
def t70516 : CertTree := (.conflictDup 2 4 4 7)
theorem t70516_ok : checkTreeNode 11 72 9 [3,0,4,8,1,6,5,0,0,2] [] [] t70516 = true := by
  decide +kernel
def t70515 : CertTree := (.conflictDup 0 2 5 7)
theorem t70515_ok : checkTreeNode 11 72 9 [3,8,4,0,1,6,5,0,0,2] [] [] t70515 = true := by
  decide +kernel
def t70514 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t70514_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,5,0,0,2] [8] [] t70514 = true := by
  decide +kernel
def t70513 : CertTree := (.conflictDup 1 3 8 10)
theorem t70513_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,5,7,8,2] [] [] t70513 = true := by
  decide +kernel
def t70512 : CertTree := (.conflictDup 0 3 5 7)
theorem t70512_ok : checkTreeNode 11 72 9 [3,6,4,0,1,8,5,7,0,2] [] [] t70512 = true := by
  decide +kernel
def t70511 : CertTree := (.conflictDup 2 4 6 8)
theorem t70511_ok : checkTreeNode 11 72 9 [3,6,4,8,1,0,5,7,0,2] [] [] t70511 = true := by
  decide +kernel
def t70510 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t70510_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,5,7,0,2] [8] [] t70510 = true := by
  decide +kernel
def t70509 : CertTree := (.advance 8 10 t110192)
theorem t70509_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,0,8,7,2] [] [] t70509 = true := by
  dsimp only [t70509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110192_ok]
  decide +kernel
def t70508 : CertTree := (.advance 8 10 t110191)
theorem t70508_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,8,0,7,2] [] [] t70508 = true := by
  dsimp only [t70508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110191_ok]
  decide +kernel
def t70507 : CertTree := (.conflictDup 3 5 8 10)
theorem t70507_ok : checkTreeNode 11 72 9 [3,0,4,8,1,5,0,0,7,2] [] [] t70507 = true := by
  decide +kernel
def t70506 : CertTree := (.advance 8 10 t110190)
theorem t70506_ok : checkTreeNode 11 72 9 [3,8,4,0,1,5,0,0,7,2] [] [] t70506 = true := by
  dsimp only [t70506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110190_ok]
  decide +kernel
def t70505 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t70505_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,0,0,7,2] [8] [] t70505 = true := by
  decide +kernel
def t70504 : CertTree := (.branch false t110186 [(1,t110187),(3,t110188),(6,t110189)])
theorem t70504_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,0,7,8,2] [] [] t70504 = true := by
  dsimp only [t70504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110186_ok,t110187_ok,t110188_ok,t110189_ok]
  decide +kernel
def t70503 : CertTree := (.branch false t110182 [(1,t110183),(3,t110184),(8,t110185)])
theorem t70503_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,8,7,0,2] [] [] t70503 = true := by
  dsimp only [t70503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110182_ok,t110183_ok,t110184_ok,t110185_ok]
  decide +kernel
def t70502 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70502_ok : checkTreeNode 11 72 9 [3,0,4,8,1,5,0,7,0,2] [] [] t70502 = true := by
  decide +kernel
def t70501 : CertTree := (.branch false t110178 [(3,t110179),(6,t110180),(8,t110181)])
theorem t70501_ok : checkTreeNode 11 72 9 [3,8,4,0,1,5,0,7,0,2] [] [] t70501 = true := by
  dsimp only [t70501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110178_ok,t110179_ok,t110180_ok,t110181_ok]
  decide +kernel
def t70500 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70500_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,0,7,0,2] [8] [] t70500 = true := by
  decide +kernel
def t70499 : CertTree := (.branch false t110174 [(1,t110175),(3,t110176),(7,t110177)])
theorem t70499_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,7,0,8,2] [] [] t70499 = true := by
  dsimp only [t70499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110174_ok,t110175_ok,t110176_ok,t110177_ok]
  decide +kernel
def t70498 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t70498_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,7,8,0,2] [] [] t70498 = true := by
  decide +kernel
def t70497 : CertTree := (.conflictDup 2 4 5 7)
theorem t70497_ok : checkTreeNode 11 72 9 [3,0,4,8,1,5,7,0,0,2] [] [] t70497 = true := by
  decide +kernel
def t70496 : CertTree := (.conflictDup 1 3 5 7)
theorem t70496_ok : checkTreeNode 11 72 9 [3,8,4,0,1,5,7,0,0,2] [] [] t70496 = true := by
  decide +kernel
def t70495 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t70495_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,7,0,0,2] [8] [] t70495 = true := by
  decide +kernel
def t70494 : CertTree := (.conflictDup 0 2 8 10)
theorem t70494_ok : checkTreeNode 11 72 9 [3,7,4,0,1,5,0,0,8,2] [] [] t70494 = true := by
  decide +kernel
def t70493 : CertTree := (.branch false t110170 [(3,t110171),(6,t110172),(8,t110173)])
theorem t70493_ok : checkTreeNode 11 72 9 [3,7,4,0,1,5,0,8,0,2] [] [] t70493 = true := by
  dsimp only [t70493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110170_ok,t110171_ok,t110172_ok,t110173_ok]
  decide +kernel
def t70492 : CertTree := (.conflictDup 0 3 4 7)
theorem t70492_ok : checkTreeNode 11 72 9 [3,7,4,0,1,5,8,0,0,2] [] [] t70492 = true := by
  decide +kernel
def t70491 : CertTree := (.conflictDup 0 3 3 6)
theorem t70491_ok : checkTreeNode 11 72 9 [3,7,4,8,1,5,0,0,0,2] [] [] t70491 = true := by
  decide +kernel
def t70490 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t70490_ok : checkTreeNode 11 72 9 [3,7,4,0,1,5,0,0,0,2] [8] [] t70490 = true := by
  decide +kernel
def t70489 : CertTree := (.advance 1 3 t110169)
theorem t70489_ok : checkTreeNode 11 72 9 [3,5,4,0,1,0,7,6,0,2] [] [] t70489 = true := by
  dsimp only [t70489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110169_ok]
  decide +kernel
def t70488 : CertTree := (.advance 1 3 t110168)
theorem t70488_ok : checkTreeNode 11 72 9 [3,5,4,0,1,0,6,7,0,2] [] [] t70488 = true := by
  dsimp only [t70488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110168_ok]
  decide +kernel
def t70487 : CertTree := (.advance 1 3 t110167)
theorem t70487_ok : checkTreeNode 11 72 9 [3,5,4,0,1,6,0,0,0,2] [] [] t70487 = true := by
  dsimp only [t70487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110167_ok]
  decide +kernel
def t38658 : CertTree := (.branch false t70540 [(1,t70541),(3,t70542),(5,t70543),(6,t70544)])
theorem t38658_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,0,6,5,2] [] [] t38658 = true := by
  dsimp only [t38658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70540_ok,t70541_ok,t70542_ok,t70543_ok,t70544_ok]
  decide +kernel
def t38657 : CertTree := (.branch false t70535 [(1,t70536),(3,t70537),(5,t70538),(7,t70539)])
theorem t38657_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,6,0,5,2] [] [] t38657 = true := by
  dsimp only [t38657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70535_ok,t70536_ok,t70537_ok,t70538_ok,t70539_ok]
  decide +kernel
def t38656 : CertTree := (.branch false t70530 [(3,t70531),(5,t70532),(6,t70533),(7,t70534)])
theorem t38656_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,0,0,5,2] [] [] t38656 = true := by
  dsimp only [t38656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70530_ok,t70531_ok,t70532_ok,t70533_ok,t70534_ok]
  decide +kernel
def t38655 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t38655_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,7,5,6,2] [] [] t38655 = true := by
  decide +kernel
def t38654 : CertTree := (.conflictDup 4 6 8 10)
theorem t38654_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,0,5,6,2] [] [] t38654 = true := by
  decide +kernel
def t38653 : CertTree := (.conflictDup 3 5 8 10)
theorem t38653_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,0,5,6,2] [] [] t38653 = true := by
  decide +kernel
def t38652 : CertTree := (.conflictDup 1 3 7 9)
theorem t38652_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,0,5,6,2] [] [] t38652 = true := by
  decide +kernel
def t38651 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38651_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,0,5,6,2] [7] [] t38651 = true := by
  decide +kernel
def t38650 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t38650_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,6,5,7,2] [] [] t38650 = true := by
  decide +kernel
def t38649 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t38649_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,6,5,0,2] [] [] t38649 = true := by
  decide +kernel
def t38648 : CertTree := (.conflictDup 2 4 6 8)
theorem t38648_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,6,5,0,2] [] [] t38648 = true := by
  decide +kernel
def t38647 : CertTree := (.conflictDup 1 3 6 8)
theorem t38647_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,6,5,0,2] [] [] t38647 = true := by
  decide +kernel
def t38646 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38646_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,6,5,0,2] [7] [] t38646 = true := by
  decide +kernel
def t38645 : CertTree := (.branch false t70525 [(1,t70526),(3,t70527),(6,t70528),(8,t70529)])
theorem t38645_ok : checkTreeNode 11 72 8 [3,0,4,0,1,6,0,5,0,2] [] [] t38645 = true := by
  dsimp only [t38645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70525_ok,t70526_ok,t70527_ok,t70528_ok,t70529_ok]
  decide +kernel
def t38644 : CertTree := (.conflictDup 0 2 8 10)
theorem t38644_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,0,5,7,2] [] [] t38644 = true := by
  decide +kernel
def t38643 : CertTree := (.branch false t70521 [(3,t70522),(5,t70523),(8,t70524)])
theorem t38643_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,7,5,0,2] [] [] t38643 = true := by
  dsimp only [t38643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70521_ok,t70522_ok,t70523_ok,t70524_ok]
  decide +kernel
def t38642 : CertTree := (.advance 4 6 t70520)
theorem t38642_ok : checkTreeNode 11 72 8 [3,6,4,0,1,7,0,5,0,2] [] [] t38642 = true := by
  dsimp only [t38642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70520_ok]
  decide +kernel
def t38641 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38641_ok : checkTreeNode 11 72 8 [3,6,4,7,1,0,0,5,0,2] [] [] t38641 = true := by
  decide +kernel
def t38640 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38640_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,0,5,0,2] [7] [] t38640 = true := by
  decide +kernel
def t38639 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t38639_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,5,7,6,2] [] [] t38639 = true := by
  decide +kernel
def t38638 : CertTree := (.conflictDup 4 6 8 10)
theorem t38638_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,5,0,6,2] [] [] t38638 = true := by
  decide +kernel
def t38637 : CertTree := (.conflictDup 3 5 8 10)
theorem t38637_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,5,0,6,2] [] [] t38637 = true := by
  decide +kernel
def t38636 : CertTree := (.advance 8 10 t70519)
theorem t38636_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,5,0,6,2] [] [] t38636 = true := by
  dsimp only [t38636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70519_ok]
  decide +kernel
def t38635 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f1883162882),(1,p 0x54a41c88e628d1483122082),(1,p 0x29081e318a14840e1882)] [])
theorem t38635_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,5,0,6,2] [7] [] t38635 = true := by
  decide +kernel
def t38634 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t38634_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,5,6,7,2] [] [] t38634 = true := by
  decide +kernel
def t38633 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t38633_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,5,6,0,2] [] [] t38633 = true := by
  decide +kernel
def t38632 : CertTree := (.conflictDup 2 4 6 8)
theorem t38632_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,5,6,0,2] [] [] t38632 = true := by
  decide +kernel
def t38631 : CertTree := (.conflictDup 1 3 6 8)
theorem t38631_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,5,6,0,2] [] [] t38631 = true := by
  decide +kernel
def t38630 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t38630_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,5,6,0,2] [7] [] t38630 = true := by
  decide +kernel
def t38629 : CertTree := (.branch false t70514 [(1,t70515),(3,t70516),(7,t70517),(8,t70518)])
theorem t38629_ok : checkTreeNode 11 72 8 [3,0,4,0,1,6,5,0,0,2] [] [] t38629 = true := by
  dsimp only [t38629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70514_ok,t70515_ok,t70516_ok,t70517_ok,t70518_ok]
  decide +kernel
def t38628 : CertTree := (.conflictDup 0 2 8 10)
theorem t38628_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,5,0,7,2] [] [] t38628 = true := by
  decide +kernel
def t38627 : CertTree := (.branch false t70510 [(3,t70511),(5,t70512),(8,t70513)])
theorem t38627_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,5,7,0,2] [] [] t38627 = true := by
  dsimp only [t38627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70510_ok,t70511_ok,t70512_ok,t70513_ok]
  decide +kernel
def t38626 : CertTree := (.conflictDup 0 3 4 7)
theorem t38626_ok : checkTreeNode 11 72 8 [3,6,4,0,1,7,5,0,0,2] [] [] t38626 = true := by
  decide +kernel
def t38625 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38625_ok : checkTreeNode 11 72 8 [3,6,4,7,1,0,5,0,0,2] [] [] t38625 = true := by
  decide +kernel
def t38624 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38624_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,5,0,0,2] [7] [] t38624 = true := by
  decide +kernel
def t38623 : CertTree := (.branch false t70505 [(1,t70506),(3,t70507),(6,t70508),(7,t70509)])
theorem t38623_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,0,0,7,2] [] [] t38623 = true := by
  dsimp only [t38623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70505_ok,t70506_ok,t70507_ok,t70508_ok,t70509_ok]
  decide +kernel
def t38622 : CertTree := (.branch false t70500 [(1,t70501),(3,t70502),(6,t70503),(8,t70504)])
theorem t38622_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,0,7,0,2] [] [] t38622 = true := by
  dsimp only [t38622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70500_ok,t70501_ok,t70502_ok,t70503_ok,t70504_ok]
  decide +kernel
def t38621 : CertTree := (.branch false t70495 [(1,t70496),(3,t70497),(7,t70498),(8,t70499)])
theorem t38621_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,7,0,0,2] [] [] t38621 = true := by
  dsimp only [t38621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70495_ok,t70496_ok,t70497_ok,t70498_ok,t70499_ok]
  decide +kernel
def t38620 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t38620_ok : checkTreeNode 11 72 8 [3,0,4,7,1,5,0,0,0,2] [] [] t38620 = true := by
  decide +kernel
def t38619 : CertTree := (.branch false t70490 [(3,t70491),(6,t70492),(7,t70493),(8,t70494)])
theorem t38619_ok : checkTreeNode 11 72 8 [3,7,4,0,1,5,0,0,0,2] [] [] t38619 = true := by
  dsimp only [t38619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70490_ok,t70491_ok,t70492_ok,t70493_ok,t70494_ok]
  decide +kernel
def t38618 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t38618_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,0,0,0,2] [7] [] t38618 = true := by
  decide +kernel
def t38617 : CertTree := (.conflictDup 1 3 8 10)
theorem t38617_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,0,6,7,2] [] [] t38617 = true := by
  decide +kernel
def t38616 : CertTree := (.advance 0 2 t70489)
theorem t38616_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,7,6,0,2] [] [] t38616 = true := by
  dsimp only [t38616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70489_ok]
  decide +kernel
def t38615 : CertTree := (.conflictDup 0 2 4 6)
theorem t38615_ok : checkTreeNode 11 72 8 [3,5,4,0,1,7,0,6,0,2] [] [] t38615 = true := by
  decide +kernel
def t38614 : CertTree := (.conflictDup 0 2 3 5)
theorem t38614_ok : checkTreeNode 11 72 8 [3,5,4,7,1,0,0,6,0,2] [] [] t38614 = true := by
  decide +kernel
def t38613 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38613_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,0,6,0,2] [7] [] t38613 = true := by
  decide +kernel
def t38612 : CertTree := (.conflictDup 1 3 8 10)
theorem t38612_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,6,0,7,2] [] [] t38612 = true := by
  decide +kernel
def t38611 : CertTree := (.advance 0 2 t70488)
theorem t38611_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,6,7,0,2] [] [] t38611 = true := by
  dsimp only [t38611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70488_ok]
  decide +kernel
def t38610 : CertTree := (.conflictDup 0 2 4 6)
theorem t38610_ok : checkTreeNode 11 72 8 [3,5,4,0,1,7,6,0,0,2] [] [] t38610 = true := by
  decide +kernel
def t38609 : CertTree := (.conflictDup 0 2 3 5)
theorem t38609_ok : checkTreeNode 11 72 8 [3,5,4,7,1,0,6,0,0,2] [] [] t38609 = true := by
  decide +kernel
def t38608 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38608_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,6,0,0,2] [7] [] t38608 = true := by
  decide +kernel
def t38607 : CertTree := (.advance 0 2 t70487)
theorem t38607_ok : checkTreeNode 11 72 8 [3,5,4,0,1,6,0,0,0,2] [] [] t38607 = true := by
  dsimp only [t38607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70487_ok]
  decide +kernel
def t18553 : CertTree := (.advance 8 10 t38658)
theorem t18553_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,6,5,2] [] [] t18553 = true := by
  dsimp only [t18553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38658_ok]
  decide +kernel
def t18552 : CertTree := (.advance 8 10 t38657)
theorem t18552_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,6,0,5,2] [] [] t18552 = true := by
  dsimp only [t18552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38657_ok]
  decide +kernel
def t18551 : CertTree := (.conflictDup 4 6 8 10)
theorem t18551_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,0,0,5,2] [] [] t18551 = true := by
  decide +kernel
def t18550 : CertTree := (.conflictDup 3 5 8 10)
theorem t18550_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,0,0,5,2] [] [] t18550 = true := by
  decide +kernel
def t18549 : CertTree := (.advance 8 10 t38656)
theorem t18549_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,0,0,5,2] [] [] t18549 = true := by
  dsimp only [t18549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38656_ok]
  decide +kernel
def t18548 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18548_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,0,5,2] [6] [] t18548 = true := by
  decide +kernel
def t18547 : CertTree := (.branch false t38651 [(1,t38652),(3,t38653),(5,t38654),(6,t38655)])
theorem t18547_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,5,6,2] [] [] t18547 = true := by
  dsimp only [t18547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38651_ok,t38652_ok,t38653_ok,t38654_ok,t38655_ok]
  decide +kernel
def t18546 : CertTree := (.branch false t38646 [(1,t38647),(3,t38648),(5,t38649),(8,t38650)])
theorem t18546_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,6,5,0,2] [] [] t18546 = true := by
  dsimp only [t18546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38646_ok,t38647_ok,t38648_ok,t38649_ok,t38650_ok]
  decide +kernel
def t18545 : CertTree := (.advance 4 6 t38645)
theorem t18545_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,0,5,0,2] [] [] t18545 = true := by
  dsimp only [t18545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38645_ok]
  decide +kernel
def t18544 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18544_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,0,5,0,2] [] [] t18544 = true := by
  decide +kernel
def t18543 : CertTree := (.branch false t38640 [(3,t38641),(5,t38642),(6,t38643),(8,t38644)])
theorem t18543_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,0,5,0,2] [] [] t18543 = true := by
  dsimp only [t18543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38640_ok,t38641_ok,t38642_ok,t38643_ok,t38644_ok]
  decide +kernel
def t18542 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18542_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,5,0,2] [6] [] t18542 = true := by
  decide +kernel
def t18541 : CertTree := (.branch false t38635 [(1,t38636),(3,t38637),(5,t38638),(7,t38639)])
theorem t18541_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,5,0,6,2] [] [] t18541 = true := by
  dsimp only [t18541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38635_ok,t38636_ok,t38637_ok,t38638_ok,t38639_ok]
  decide +kernel
def t18540 : CertTree := (.branch false t38630 [(1,t38631),(3,t38632),(5,t38633),(8,t38634)])
theorem t18540_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,5,6,0,2] [] [] t18540 = true := by
  dsimp only [t18540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38630_ok,t38631_ok,t38632_ok,t38633_ok,t38634_ok]
  decide +kernel
def t18539 : CertTree := (.advance 4 6 t38629)
theorem t18539_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,5,0,0,2] [] [] t18539 = true := by
  dsimp only [t18539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38629_ok]
  decide +kernel
def t18538 : CertTree := (.dual 10002 [(313,p 0xaaa520e548314398818c3162882),(937,p 0xaaa520e3c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t18538_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,5,0,0,2] [] [] t18538 = true := by
  decide +kernel
def t18537 : CertTree := (.branch false t38624 [(3,t38625),(5,t38626),(7,t38627),(8,t38628)])
theorem t18537_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,5,0,0,2] [] [] t18537 = true := by
  dsimp only [t18537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38624_ok,t38625_ok,t38626_ok,t38627_ok,t38628_ok]
  decide +kernel
def t18536 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18536_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,5,0,0,2] [6] [] t18536 = true := by
  decide +kernel
def t18535 : CertTree := (.branch false t38618 [(1,t38619),(3,t38620),(6,t38621),(7,t38622),(8,t38623)])
theorem t18535_ok : checkTreeNode 11 72 7 [3,0,4,0,1,5,0,0,0,2] [] [] t18535 = true := by
  dsimp only [t18535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38618_ok,t38619_ok,t38620_ok,t38621_ok,t38622_ok,t38623_ok]
  decide +kernel
def t18534 : CertTree := (.conflictDup 0 2 8 10)
theorem t18534_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,0,0,6,2] [] [] t18534 = true := by
  decide +kernel
def t18533 : CertTree := (.branch false t38613 [(3,t38614),(5,t38615),(6,t38616),(8,t38617)])
theorem t18533_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,0,6,0,2] [] [] t18533 = true := by
  dsimp only [t18533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38613_ok,t38614_ok,t38615_ok,t38616_ok,t38617_ok]
  decide +kernel
def t18532 : CertTree := (.branch false t38608 [(3,t38609),(5,t38610),(7,t38611),(8,t38612)])
theorem t18532_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,6,0,0,2] [] [] t18532 = true := by
  dsimp only [t18532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38608_ok,t38609_ok,t38610_ok,t38611_ok,t38612_ok]
  decide +kernel
def t18531 : CertTree := (.advance 4 6 t38607)
theorem t18531_ok : checkTreeNode 11 72 7 [3,5,4,0,1,6,0,0,0,2] [] [] t18531 = true := by
  dsimp only [t18531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38607_ok]
  decide +kernel
def t18530 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t18530_ok : checkTreeNode 11 72 7 [3,5,4,6,1,0,0,0,0,2] [] [] t18530 = true := by
  decide +kernel
def t18529 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t18529_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,0,0,0,2] [6] [] t18529 = true := by
  decide +kernel
def t6754 : CertTree := (.branch false t18548 [(1,t18549),(3,t18550),(5,t18551),(6,t18552),(7,t18553)])
theorem t6754_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,0,5,2] [] [] t6754 = true := by
  dsimp only [t6754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18548_ok,t18549_ok,t18550_ok,t18551_ok,t18552_ok,t18553_ok]
  decide +kernel
def t6753 : CertTree := (.branch false t18542 [(1,t18543),(3,t18544),(5,t18545),(6,t18546),(8,t18547)])
theorem t6753_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,5,0,2] [] [] t6753 = true := by
  dsimp only [t6753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18542_ok,t18543_ok,t18544_ok,t18545_ok,t18546_ok,t18547_ok]
  decide +kernel
def t6752 : CertTree := (.branch false t18536 [(1,t18537),(3,t18538),(5,t18539),(7,t18540),(8,t18541)])
theorem t6752_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,5,0,0,2] [] [] t6752 = true := by
  dsimp only [t6752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18536_ok,t18537_ok,t18538_ok,t18539_ok,t18540_ok,t18541_ok]
  decide +kernel
def t6751 : CertTree := (.advance 4 6 t18535)
theorem t6751_ok : checkTreeNode 11 72 6 [3,0,4,0,1,5,0,0,0,2] [] [] t6751 = true := by
  dsimp only [t6751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18535_ok]
  decide +kernel
def t6750 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t6750_ok : checkTreeNode 11 72 6 [3,0,4,5,1,0,0,0,0,2] [] [] t6750 = true := by
  decide +kernel
def t6749 : CertTree := (.branch false t18529 [(3,t18530),(5,t18531),(6,t18532),(7,t18533),(8,t18534)])
theorem t6749_ok : checkTreeNode 11 72 6 [3,5,4,0,1,0,0,0,0,2] [] [] t6749 = true := by
  dsimp only [t6749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18529_ok,t18530_ok,t18531_ok,t18532_ok,t18533_ok,t18534_ok]
  decide +kernel
def t6748 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6748_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,0,0,2] [5] [] t6748 = true := by
  decide +kernel
def t1927 : CertTree := (.branch false t6748 [(1,t6749),(3,t6750),(5,t6751),(6,t6752),(7,t6753),(8,t6754)])
theorem t1927_ok : checkTreeNode 11 72 5 [3,0,4,0,1,0,0,0,0,2] [] [] t1927 = true := by
  dsimp only [t1927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6748_ok,t6749_ok,t6750_ok,t6751_ok,t6752_ok,t6753_ok,t6754_ok]
  decide +kernel
end Pure11L72
