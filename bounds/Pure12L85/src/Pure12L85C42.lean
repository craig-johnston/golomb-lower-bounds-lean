import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208229 : CertTree := (.conflictDup 5 7 7 10)
theorem t208229_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,15,4,14,3,5] [] [] t208229 = true := by
  decide +kernel
def t208228 : CertTree := (.conflictDup 3 5 8 11)
theorem t208228_ok : checkTreeNode 12 85 16 [1,9,2,15,7,6,0,4,14,3,5] [] [] t208228 = true := by
  decide +kernel
def t208227 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208227_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,0,4,14,3,5] [15] [] t208227 = true := by
  decide +kernel
def t208226 : CertTree := (.conflictDup 6 8 8 10)
theorem t208226_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,14,4,15,3,5] [] [] t208226 = true := by
  decide +kernel
def t208225 : CertTree := (.conflictDup 2 5 5 8)
theorem t208225_ok : checkTreeNode 12 85 16 [1,9,2,15,7,6,14,4,0,3,5] [] [] t208225 = true := by
  decide +kernel
def t208224 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208224_ok : checkTreeNode 12 85 16 [1,9,2,0,7,6,14,4,0,3,5] [15] [] t208224 = true := by
  decide +kernel
def t201869 : CertTree := (.branch false t208227 [(3,t208228),(6,t208229)])
theorem t201869_ok : checkTreeNode 12 85 15 [1,9,2,0,7,6,0,4,14,3,5] [] [] t201869 = true := by
  dsimp only [t201869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208227_ok,t208228_ok,t208229_ok]
  decide +kernel
def t201868 : CertTree := (.branch false t208224 [(3,t208225),(8,t208226)])
theorem t201868_ok : checkTreeNode 12 85 15 [1,9,2,0,7,6,14,4,0,3,5] [] [] t201868 = true := by
  dsimp only [t201868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208224_ok,t208225_ok,t208226_ok]
  decide +kernel
def t201867 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t201867_ok : checkTreeNode 12 85 15 [1,9,2,14,7,6,0,4,0,3,5] [] [] t201867 = true := by
  decide +kernel
def t201866 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201866_ok : checkTreeNode 12 85 15 [1,9,2,0,7,6,0,4,0,3,5] [14] [] t201866 = true := by
  decide +kernel
def t187379 : CertTree := (.branch false t201866 [(3,t201867),(6,t201868),(8,t201869)])
theorem t187379_ok : checkTreeNode 12 85 14 [1,9,2,0,7,6,0,4,0,3,5] [] [] t187379 = true := by
  dsimp only [t187379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201866_ok,t201867_ok,t201868_ok,t201869_ok]
  decide +kernel
def t159785 : CertTree := (.advance 4 6 t187379)
theorem t159785_ok : checkTreeNode 12 85 13 [1,9,2,0,7,6,0,4,0,3,5] [] [] t159785 = true := by
  dsimp only [t159785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187379_ok]
  decide +kernel
def t121120 : CertTree := (.advance 0 3 t159785)
theorem t121120_ok : checkTreeNode 12 85 12 [1,9,2,0,7,6,0,4,0,3,5] [] [] t121120 = true := by
  dsimp only [t121120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159785_ok]
  decide +kernel
def t83806 : CertTree := (.advance 1 3 t121120)
theorem t83806_ok : checkTreeNode 12 85 11 [1,9,2,0,7,6,0,4,0,3,5] [] [] t83806 = true := by
  dsimp only [t83806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121120_ok]
  decide +kernel
def t47767 : CertTree := (.conflictDup 4 6 7 9)
theorem t47767_ok : checkTreeNode 12 85 10 [1,0,2,0,7,6,0,4,9,3,5] [] [] t47767 = true := by
  decide +kernel
def t47766 : CertTree := (.conflictDup 4 6 6 8)
theorem t47766_ok : checkTreeNode 12 85 10 [1,0,2,0,7,6,9,4,0,3,5] [] [] t47766 = true := by
  decide +kernel
def t47765 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47765_ok : checkTreeNode 12 85 10 [1,0,2,9,7,6,0,4,0,3,5] [] [] t47765 = true := by
  decide +kernel
def t47764 : CertTree := (.advance 0 2 t83806)
theorem t47764_ok : checkTreeNode 12 85 10 [1,9,2,0,7,6,0,4,0,3,5] [] [] t47764 = true := by
  dsimp only [t47764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83806_ok]
  decide +kernel
def t47763 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47763_ok : checkTreeNode 12 85 10 [1,0,2,0,7,6,0,4,0,3,5] [9] [] t47763 = true := by
  decide +kernel
def t47762 : CertTree := (.conflictDup 4 6 7 9)
theorem t47762_ok : checkTreeNode 12 85 10 [1,0,2,0,6,7,0,4,9,3,5] [] [] t47762 = true := by
  decide +kernel
def t47761 : CertTree := (.conflictDup 4 6 6 8)
theorem t47761_ok : checkTreeNode 12 85 10 [1,0,2,0,6,7,9,4,0,3,5] [] [] t47761 = true := by
  decide +kernel
def t47760 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47760_ok : checkTreeNode 12 85 10 [1,0,2,9,6,7,0,4,0,3,5] [] [] t47760 = true := by
  decide +kernel
def t47759 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468c41852082902),(2,p 0x94a439ce)] [])
theorem t47759_ok : checkTreeNode 12 85 10 [1,9,2,0,6,7,0,4,0,3,5] [] [] t47759 = true := by
  decide +kernel
def t47758 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47758_ok : checkTreeNode 12 85 10 [1,0,2,0,6,7,0,4,0,3,5] [9] [] t47758 = true := by
  decide +kernel
def t24379 : CertTree := (.branch false t47763 [(1,t47764),(3,t47765),(6,t47766),(8,t47767)])
theorem t24379_ok : checkTreeNode 12 85 9 [1,0,2,0,7,6,0,4,0,3,5] [] [] t24379 = true := by
  dsimp only [t24379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47763_ok,t47764_ok,t47765_ok,t47766_ok,t47767_ok]
  decide +kernel
def t24378 : CertTree := (.branch false t47758 [(1,t47759),(3,t47760),(6,t47761),(8,t47762)])
theorem t24378_ok : checkTreeNode 12 85 9 [1,0,2,0,6,7,0,4,0,3,5] [] [] t24378 = true := by
  dsimp only [t24378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47758_ok,t47759_ok,t47760_ok,t47761_ok,t47762_ok]
  decide +kernel
def t11666 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11666_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,4,7,3,5] [] [] t11666 = true := by
  decide +kernel
def t11665 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11665_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,7,4,0,3,5] [] [] t11665 = true := by
  decide +kernel
def t11664 : CertTree := (.advance 9 11 t24379)
theorem t11664_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,0,4,0,3,5] [] [] t11664 = true := by
  dsimp only [t11664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24379_ok]
  decide +kernel
def t11663 : CertTree := (.dual 9999 [(71,p 0xb9694172ce622414820a3223882),(61,p 0xb96941320e62241481ca31a3082),(1167,p 0xb96941320e61e314814a3122082),(61,p 0xb96941120e61e314814a3122082),(183,p 0x25292241cc18a5122082)] [])
theorem t11663_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,0,4,0,3,5] [] [] t11663 = true := by
  decide +kernel
def t11662 : CertTree := (.conflictDup 0 2 9 11)
theorem t11662_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,0,4,0,3,5] [] [] t11662 = true := by
  decide +kernel
def t11661 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11661_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,4,0,3,5] [7] [] t11661 = true := by
  decide +kernel
def t11660 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11660_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,4,7,3,5] [] [] t11660 = true := by
  decide +kernel
def t11659 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t11659_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,7,4,0,3,5] [] [] t11659 = true := by
  decide +kernel
def t11658 : CertTree := (.advance 9 11 t24378)
theorem t11658_ok : checkTreeNode 12 85 8 [1,0,2,0,6,7,0,4,0,3,5] [] [] t11658 = true := by
  dsimp only [t11658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24378_ok]
  decide +kernel
def t11657 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t11657_ok : checkTreeNode 12 85 8 [1,0,2,7,6,0,0,4,0,3,5] [] [] t11657 = true := by
  decide +kernel
def t11656 : CertTree := (.conflictDup 0 2 9 11)
theorem t11656_ok : checkTreeNode 12 85 8 [1,7,2,0,6,0,0,4,0,3,5] [] [] t11656 = true := by
  decide +kernel
def t11655 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t11655_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,4,0,3,5] [7] [] t11655 = true := by
  decide +kernel
def t4743 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4743_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,4,6,3,5] [] [] t4743 = true := by
  decide +kernel
def t4742 : CertTree := (.dual 10002 [(556,p 0x172d2816939344f1883162882),(555,p 0x172d2814939144b1483122082),(278,p 0x112c910830e1882),(278,p 0xd14a50e1882)] [])
theorem t4742_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,4,0,3,5] [] [] t4742 = true := by
  decide +kernel
def t4741 : CertTree := (.branch false t11661 [(1,t11662),(3,t11663),(4,t11664),(6,t11665),(8,t11666)])
theorem t4741_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,4,0,3,5] [] [] t4741 = true := by
  dsimp only [t4741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11661_ok,t11662_ok,t11663_ok,t11664_ok,t11665_ok,t11666_ok]
  decide +kernel
def t4740 : CertTree := (.branch false t11655 [(1,t11656),(3,t11657),(5,t11658),(6,t11659),(8,t11660)])
theorem t4740_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,4,0,3,5] [] [] t4740 = true := by
  dsimp only [t4740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11655_ok,t11656_ok,t11657_ok,t11658_ok,t11659_ok,t11660_ok]
  decide +kernel
def t4739 : CertTree := (.conflictDup 2 4 9 11)
theorem t4739_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,4,0,3,5] [] [] t4739 = true := by
  decide +kernel
def t4738 : CertTree := (.conflictDup 1 3 9 11)
theorem t4738_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,4,0,3,5] [] [] t4738 = true := by
  decide +kernel
def t4737 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4737_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,4,0,3,5] [6] [] t4737 = true := by
  decide +kernel
def t1677 : CertTree := (.branch false t4737 [(1,t4738),(3,t4739),(4,t4740),(5,t4741),(6,t4742),(8,t4743)])
theorem t1677_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,4,0,3,5] [] [] t1677 = true := by
  dsimp only [t1677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4737_ok,t4738_ok,t4739_ok,t4740_ok,t4741_ok,t4742_ok,t4743_ok]
  decide +kernel
def t1676 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f1883162882),(1,p 0xb96b50b5a45ad04d13cd1483122082),(2,p 0xb96b50b5a45ad04513cd1083122082),(3,p 0x172d6a16b4913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t1676_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,4,5,3,0] [] [] t1676 = true := by
  decide +kernel
def t1675 : CertTree := (.dual 9999 [(165,p 0xb96b5172d281693954511883162882),(331,p 0xb96b5172d2816939144f1483162882),(578,p 0xb96b5172d2816939144d1483122082),(83,p 0x2e5ad43cb10840e1082),(579,p 0x2e5ad434b10840a1082),(578,p 0x2e5ad418c60a1082)] [])
theorem t1675_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,5,4,0,3,0] [] [] t1675 = true := by
  decide +kernel
def t1674 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d282641cc44d1483122082),(104,p 0xb96b5172d282641cc44b1483122082),(208,p 0xb96b5172d282241cc3cb1483122082),(105,p 0x172d6a10738b10840e1882),(208,p 0x2e5ad414a50e1882)] [])
theorem t1674_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,4,0,3,0] [] [] t1674 = true := by
  decide +kernel
def t1673 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d2826890628d1483122082),(104,p 0xb96b5172d2826890628b1483122082),(208,p 0xb96b5172d282288e628b1483122082),(105,p 0x172d6a22318c10840e1882),(208,p 0x2e5ad418c60e1882)] [])
theorem t1673_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,4,0,3,0] [] [] t1673 = true := by
  decide +kernel
def t1672 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d28268a2314814a3122082),(104,p 0xb96b5172d28268a2294814a3122082),(208,p 0xb96b5172d282289e294814a3122082),(105,p 0x2e5ad444d14a50e1882),(208,p 0xb96b50d14a50e1882)] [])
theorem t1672_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,4,0,3,0] [] [] t1672 = true := by
  decide +kernel
def t1671 : CertTree := (.dual 10 [(1,p 0xb96b5172d282689e68a41842082102),(1,p 0x2e5ad42d292279a2908),(1,p 0x172d6a1e6962108),(1,p 0x5ad6)] [])
theorem t1671_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,4,0,3,0] [] [] t1671 = true := by
  decide +kernel
def t1670 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f1883162882),(1,p 0x172d6a2e5a504d13cd1483122082),(2,p 0x172d6a2e5a504513cd1083122082),(3,p 0x172d6a1694913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t1670_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,4,0,3,0] [5] [] t1670 = true := by
  decide +kernel
def t437 : CertTree := (.dual 10001 [(60,p 0xbaeba689e39481ca3162882),(181,p 0xbaeba689e39481ca3122082),(964,p 0xbaeba689e314814a3122082),(60,p 0xbaeaa689e314814a3122082),(181,p 0xbae9a289e314814a3122082),(120,p 0x5d74513cd14a4122082),(121,p 0x174d144f14a50e1882)] [])
theorem t437_ok : checkTreeNode 12 85 5 [1,0,2,4,0,0,0,0,0,0,3] [] [] t437 = true := by
  decide +kernel
def t436 : CertTree := (.dual 20 [(1,p 0xbae9a679e58a41852082902),(3,p 0xbaa9a279a48841842082102),(1,p 0x2e9a279a314a),(5,p 0x2a9a279a294a)] [])
theorem t436_ok : checkTreeNode 12 85 5 [1,4,2,0,0,0,0,0,0,0,3] [] [] t436 = true := by
  decide +kernel
def t435 : CertTree := (.dual 48 [(2,p 0x175d75d344f1883162882),(1,p 0x175d74d13cd1483122082),(2,p 0x175d74513cd1083122082),(3,p 0x5d74513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t435_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,0,0,0,3] [4] [] t435 = true := by
  decide +kernel
def t433 : CertTree := (.dual 10001 [(59,p 0x172d6a16b4975d344f1c83162882),(353,p 0x172d6a16b4975d33cf1883162882),(117,p 0x172d6a16b4975533cf1883122082),(59,p 0x172d6a16b4974cf3cd1883122082),(530,p 0x172d6a16b4954cf3cb14830e1882),(882,p 0x172d6a16b4933cf34910830e1882)] [])
theorem t433_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,0,4,3,0] [] [] t433 = true := by
  decide +kernel
def t432 : CertTree := (.branch false t1670 [(1,t1671),(3,t1672),(4,t1673),(5,t1674),(6,t1675),(8,t1676),(10,t1677)])
theorem t432_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,0,4,0,3,0] [] [] t432 = true := by
  dsimp only [t432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1670_ok,t1671_ok,t1672_ok,t1673_ok,t1674_ok,t1675_ok,t1676_ok,t1677_ok]
  decide +kernel
end Pure12L85
