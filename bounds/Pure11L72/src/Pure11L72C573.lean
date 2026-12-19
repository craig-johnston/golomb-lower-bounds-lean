import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228013 : CertTree := (.conflictDup 2 6 6 9)
theorem t228013_ok : checkTreeNode 11 72 16 [3,5,1,15,10,4,12,7,11,2] [] [] t228013 = true := by
  decide +kernel
def t228012 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t228012_ok : checkTreeNode 11 72 16 [3,5,1,0,10,4,12,7,11,2] [15] [] t228012 = true := by
  decide +kernel
def t228011 : CertTree := (.conflictDup 2 4 7 9)
theorem t228011_ok : checkTreeNode 11 72 16 [3,6,1,15,4,8,14,5,11,2] [] [] t228011 = true := by
  decide +kernel
def t228010 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228010_ok : checkTreeNode 11 72 16 [3,6,1,0,4,8,14,5,11,2] [15] [] t228010 = true := by
  decide +kernel
def t224893 : CertTree := (.branch false t228012 [(3,t228013)])
theorem t224893_ok : checkTreeNode 11 72 15 [3,5,1,0,10,4,12,7,11,2] [] [] t224893 = true := by
  dsimp only [t224893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228012_ok,t228013_ok]
  decide +kernel
def t224892 : CertTree := (.conflictDup 5 7 7 10)
theorem t224892_ok : checkTreeNode 11 72 15 [3,8,1,0,4,6,14,13,5,2] [] [] t224892 = true := by
  decide +kernel
def t224891 : CertTree := (.conflictDup 3 5 7 9)
theorem t224891_ok : checkTreeNode 11 72 15 [3,8,1,14,4,6,0,13,5,2] [] [] t224891 = true := by
  decide +kernel
def t224890 : CertTree := (.dual 1 [] [])
theorem t224890_ok : checkTreeNode 11 72 15 [3,8,1,0,4,6,0,13,5,2] [14] [] t224890 = true := by
  decide +kernel
def t224889 : CertTree := (.conflictDup 5 7 7 9)
theorem t224889_ok : checkTreeNode 11 72 15 [3,8,1,0,4,6,13,14,5,2] [] [] t224889 = true := by
  decide +kernel
def t224888 : CertTree := (.conflictDup 2 5 5 7)
theorem t224888_ok : checkTreeNode 11 72 15 [3,8,1,14,4,6,13,0,5,2] [] [] t224888 = true := by
  decide +kernel
def t224887 : CertTree := (.dual 1 [(1,p 0x84202106)] [])
theorem t224887_ok : checkTreeNode 11 72 15 [3,8,1,0,4,6,13,0,5,2] [14] [] t224887 = true := by
  decide +kernel
def t224886 : CertTree := (.branch false t228010 [(3,t228011)])
theorem t224886_ok : checkTreeNode 11 72 15 [3,6,1,0,4,8,14,5,11,2] [] [] t224886 = true := by
  dsimp only [t224886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228010_ok,t228011_ok]
  decide +kernel
def t224885 : CertTree := (.conflictDup 3 5 7 10)
theorem t224885_ok : checkTreeNode 11 72 15 [3,6,1,14,4,8,0,5,11,2] [] [] t224885 = true := by
  decide +kernel
def t224884 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t224884_ok : checkTreeNode 11 72 15 [3,6,1,0,4,8,0,5,11,2] [14] [] t224884 = true := by
  decide +kernel
def t224883 : CertTree := (.conflictDup 2 4 8 10)
theorem t224883_ok : checkTreeNode 11 72 15 [3,6,1,14,4,8,11,5,13,2] [] [] t224883 = true := by
  decide +kernel
def t224882 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224882_ok : checkTreeNode 11 72 15 [3,6,1,0,4,8,11,5,13,2] [14] [] t224882 = true := by
  decide +kernel
def t217977 : CertTree := (.conflictDup 5 7 7 9)
theorem t217977_ok : checkTreeNode 11 72 14 [3,5,1,0,11,4,13,7,10,2] [] [] t217977 = true := by
  decide +kernel
def t217976 : CertTree := (.conflictDup 1 4 7 10)
theorem t217976_ok : checkTreeNode 11 72 14 [3,5,1,13,11,4,0,7,10,2] [] [] t217976 = true := by
  decide +kernel
def t217975 : CertTree := (.dual 2 [(1,p 0x78e730420c2104)] [])
theorem t217975_ok : checkTreeNode 11 72 14 [3,5,1,0,11,4,0,7,10,2] [13] [] t217975 = true := by
  decide +kernel
def t217974 : CertTree := (.advance 4 6 t224893)
theorem t217974_ok : checkTreeNode 11 72 14 [3,5,1,0,10,4,12,7,11,2] [] [] t217974 = true := by
  dsimp only [t217974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224893_ok]
  decide +kernel
def t217973 : CertTree := (.conflictDup 4 6 7 10)
theorem t217973_ok : checkTreeNode 11 72 14 [3,8,1,0,4,13,6,10,5,2] [] [] t217973 = true := by
  decide +kernel
def t217972 : CertTree := (.conflictDup 3 5 7 10)
theorem t217972_ok : checkTreeNode 11 72 14 [3,8,1,13,4,0,6,10,5,2] [] [] t217972 = true := by
  decide +kernel
def t217971 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217971_ok : checkTreeNode 11 72 14 [3,8,1,0,4,0,6,10,5,2] [13] [] t217971 = true := by
  decide +kernel
def t217970 : CertTree := (.conflictDup 4 7 7 10)
theorem t217970_ok : checkTreeNode 11 72 14 [3,8,1,0,4,10,6,13,5,2] [] [] t217970 = true := by
  decide +kernel
def t217969 : CertTree := (.conflictDup 2 4 4 6)
theorem t217969_ok : checkTreeNode 11 72 14 [3,8,1,13,4,10,6,0,5,2] [] [] t217969 = true := by
  decide +kernel
def t217968 : CertTree := (.dual 10001 [(1429,p 0x152507162906),(1428,p 0x2508162106)] [])
theorem t217968_ok : checkTreeNode 11 72 14 [3,8,1,0,4,10,6,0,5,2] [13] [] t217968 = true := by
  decide +kernel
def t217967 : CertTree := (.branch false t224890 [(3,t224891),(6,t224892)])
theorem t217967_ok : checkTreeNode 11 72 14 [3,8,1,0,4,6,0,13,5,2] [] [] t217967 = true := by
  dsimp only [t217967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224890_ok,t224891_ok,t224892_ok]
  decide +kernel
def t217966 : CertTree := (.branch false t224887 [(3,t224888),(7,t224889)])
theorem t217966_ok : checkTreeNode 11 72 14 [3,8,1,0,4,6,13,0,5,2] [] [] t217966 = true := by
  dsimp only [t217966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224887_ok,t224888_ok,t224889_ok]
  decide +kernel
def t217965 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t217965_ok : checkTreeNode 11 72 14 [3,8,1,13,4,6,0,0,5,2] [] [] t217965 = true := by
  decide +kernel
def t217964 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t217964_ok : checkTreeNode 11 72 14 [3,8,1,0,4,6,0,0,5,2] [13] [] t217964 = true := by
  decide +kernel
def t217963 : CertTree := (.branch false t224884 [(3,t224885),(6,t224886)])
theorem t217963_ok : checkTreeNode 11 72 14 [3,6,1,0,4,8,0,5,11,2] [] [] t217963 = true := by
  dsimp only [t217963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224884_ok,t224885_ok,t224886_ok]
  decide +kernel
def t217962 : CertTree := (.branch false t224882 [(3,t224883)])
theorem t217962_ok : checkTreeNode 11 72 14 [3,6,1,0,4,8,11,5,13,2] [] [] t217962 = true := by
  dsimp only [t217962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224882_ok,t224883_ok]
  decide +kernel
def t217961 : CertTree := (.conflictDup 1 5 5 8)
theorem t217961_ok : checkTreeNode 11 72 14 [3,6,1,13,4,8,11,5,0,2] [] [] t217961 = true := by
  decide +kernel
def t217960 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217960_ok : checkTreeNode 11 72 14 [3,6,1,0,4,8,11,5,0,2] [13] [] t217960 = true := by
  decide +kernel
def t203617 : CertTree := (.branch false t217975 [(3,t217976),(6,t217977)])
theorem t203617_ok : checkTreeNode 11 72 13 [3,5,1,0,11,4,0,7,10,2] [] [] t203617 = true := by
  dsimp only [t203617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217975_ok,t217976_ok,t217977_ok]
  decide +kernel
def t203616 : CertTree := (.conflictDup 5 7 8 10)
theorem t203616_ok : checkTreeNode 11 72 13 [3,5,1,0,11,4,10,7,12,2] [] [] t203616 = true := by
  decide +kernel
def t203615 : CertTree := (.conflictDup 0 4 5 8)
theorem t203615_ok : checkTreeNode 11 72 13 [3,5,1,12,11,4,10,7,0,2] [] [] t203615 = true := by
  decide +kernel
def t203614 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203614_ok : checkTreeNode 11 72 13 [3,5,1,0,11,4,10,7,0,2] [12] [] t203614 = true := by
  decide +kernel
def t203613 : CertTree := (.advance 8 10 t217974)
theorem t203613_ok : checkTreeNode 11 72 13 [3,5,1,0,10,4,12,7,11,2] [] [] t203613 = true := by
  dsimp only [t203613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217974_ok]
  decide +kernel
def t203612 : CertTree := (.conflictDup 2 4 8 10)
theorem t203612_ok : checkTreeNode 11 72 13 [3,5,1,12,10,4,0,7,11,2] [] [] t203612 = true := by
  decide +kernel
def t203611 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t203611_ok : checkTreeNode 11 72 13 [3,5,1,0,10,4,0,7,11,2] [12] [] t203611 = true := by
  decide +kernel
def t203610 : CertTree := (.conflictDup 4 6 8 10)
theorem t203610_ok : checkTreeNode 11 72 13 [3,5,1,0,10,4,11,7,12,2] [] [] t203610 = true := by
  decide +kernel
def t203609 : CertTree := (.conflictDup 1 4 6 8)
theorem t203609_ok : checkTreeNode 11 72 13 [3,5,1,12,10,4,11,7,0,2] [] [] t203609 = true := by
  decide +kernel
def t203608 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203608_ok : checkTreeNode 11 72 13 [3,5,1,0,10,4,11,7,0,2] [12] [] t203608 = true := by
  decide +kernel
def t203607 : CertTree := (.branch false t217971 [(3,t217972),(5,t217973)])
theorem t203607_ok : checkTreeNode 11 72 13 [3,8,1,0,4,0,6,10,5,2] [] [] t203607 = true := by
  dsimp only [t203607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217971_ok,t217972_ok,t217973_ok]
  decide +kernel
def t203606 : CertTree := (.branch false t217968 [(3,t217969),(7,t217970)])
theorem t203606_ok : checkTreeNode 11 72 13 [3,8,1,0,4,10,6,0,5,2] [] [] t203606 = true := by
  dsimp only [t203606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217968_ok,t217969_ok,t217970_ok]
  decide +kernel
def t203605 : CertTree := (.branch false t217964 [(3,t217965),(6,t217966),(7,t217967)])
theorem t203605_ok : checkTreeNode 11 72 13 [3,8,1,0,4,6,0,0,5,2] [] [] t203605 = true := by
  dsimp only [t203605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217964_ok,t217965_ok,t217966_ok,t217967_ok]
  decide +kernel
def t203604 : CertTree := (.conflictDup 5 7 7 10)
theorem t203604_ok : checkTreeNode 11 72 13 [3,6,1,0,4,11,8,5,12,2] [] [] t203604 = true := by
  decide +kernel
def t203603 : CertTree := (.conflictDup 2 4 6 8)
theorem t203603_ok : checkTreeNode 11 72 13 [3,6,1,12,4,11,8,5,0,2] [] [] t203603 = true := by
  decide +kernel
def t203602 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203602_ok : checkTreeNode 11 72 13 [3,6,1,0,4,11,8,5,0,2] [12] [] t203602 = true := by
  decide +kernel
def t203601 : CertTree := (.advance 8 10 t217963)
theorem t203601_ok : checkTreeNode 11 72 13 [3,6,1,0,4,8,0,5,11,2] [] [] t203601 = true := by
  dsimp only [t203601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217963_ok]
  decide +kernel
def t203600 : CertTree := (.branch false t217960 [(3,t217961),(8,t217962)])
theorem t203600_ok : checkTreeNode 11 72 13 [3,6,1,0,4,8,11,5,0,2] [] [] t203600 = true := by
  dsimp only [t203600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217960_ok,t217961_ok,t217962_ok]
  decide +kernel
def t203599 : CertTree := (.conflictDup 4 7 7 9)
theorem t203599_ok : checkTreeNode 11 72 13 [3,6,1,0,4,11,5,8,12,2] [] [] t203599 = true := by
  decide +kernel
def t203598 : CertTree := (.conflictDup 2 4 6 8)
theorem t203598_ok : checkTreeNode 11 72 13 [3,6,1,12,4,11,5,8,0,2] [] [] t203598 = true := by
  decide +kernel
def t203597 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203597_ok : checkTreeNode 11 72 13 [3,6,1,0,4,11,5,8,0,2] [12] [] t203597 = true := by
  decide +kernel
def t177673 : CertTree := (.conflictDup 2 5 7 10)
theorem t177673_ok : checkTreeNode 11 72 12 [3,0,1,5,11,4,10,8,7,2] [] [] t177673 = true := by
  decide +kernel
def t177672 : CertTree := (.conflictDup 1 4 7 10)
theorem t177672_ok : checkTreeNode 11 72 12 [3,11,1,5,0,4,10,8,7,2] [] [] t177672 = true := by
  decide +kernel
def t177671 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177671_ok : checkTreeNode 11 72 12 [3,0,1,5,0,4,10,8,7,2] [11] [] t177671 = true := by
  decide +kernel
def t177670 : CertTree := (.conflictDup 2 5 7 9)
theorem t177670_ok : checkTreeNode 11 72 12 [3,0,1,5,11,4,8,10,7,2] [] [] t177670 = true := by
  decide +kernel
def t177669 : CertTree := (.conflictDup 1 4 7 9)
theorem t177669_ok : checkTreeNode 11 72 12 [3,11,1,5,0,4,8,10,7,2] [] [] t177669 = true := by
  decide +kernel
def t177668 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177668_ok : checkTreeNode 11 72 12 [3,0,1,5,0,4,8,10,7,2] [11] [] t177668 = true := by
  decide +kernel
def t177667 : CertTree := (.dual 3 [(1,p 0xd24420c2104)] [])
theorem t177667_ok : checkTreeNode 11 72 12 [3,5,1,0,0,4,11,7,10,2] [] [] t177667 = true := by
  decide +kernel
def t177666 : CertTree := (.advance 8 10 t203617)
theorem t177666_ok : checkTreeNode 11 72 12 [3,5,1,0,11,4,0,7,10,2] [] [] t177666 = true := by
  dsimp only [t177666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203617_ok]
  decide +kernel
def t177665 : CertTree := (.conflictDup 2 4 8 10)
theorem t177665_ok : checkTreeNode 11 72 12 [3,5,1,11,0,4,0,7,10,2] [] [] t177665 = true := by
  decide +kernel
def t177664 : CertTree := (.dual 10000 [(294,p 0x151ce61e58a41852082102),(1471,p 0x88e730f2c420c2104),(588,p 0x78e730d24420c2104),(294,p 0x1ce7162108),(882,p 0x739c294a)] [])
theorem t177664_ok : checkTreeNode 11 72 12 [3,5,1,0,0,4,0,7,10,2] [11] [] t177664 = true := by
  decide +kernel
def t177663 : CertTree := (.dual 3 [(1,p 0xd24420c2104)] [])
theorem t177663_ok : checkTreeNode 11 72 12 [3,5,1,0,0,4,10,7,11,2] [] [] t177663 = true := by
  decide +kernel
def t177662 : CertTree := (.branch false t203614 [(3,t203615),(8,t203616)])
theorem t177662_ok : checkTreeNode 11 72 12 [3,5,1,0,11,4,10,7,0,2] [] [] t177662 = true := by
  dsimp only [t177662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203614_ok,t203615_ok,t203616_ok]
  decide +kernel
def t177661 : CertTree := (.conflictDup 1 4 6 8)
theorem t177661_ok : checkTreeNode 11 72 12 [3,5,1,11,0,4,10,7,0,2] [] [] t177661 = true := by
  decide +kernel
def t177660 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t177660_ok : checkTreeNode 11 72 12 [3,5,1,0,0,4,10,7,0,2] [11] [] t177660 = true := by
  decide +kernel
def t177659 : CertTree := (.branch false t203611 [(3,t203612),(6,t203613)])
theorem t177659_ok : checkTreeNode 11 72 12 [3,5,1,0,10,4,0,7,11,2] [] [] t177659 = true := by
  dsimp only [t177659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203611_ok,t203612_ok,t203613_ok]
  decide +kernel
def t177658 : CertTree := (.branch false t203608 [(3,t203609),(8,t203610)])
theorem t177658_ok : checkTreeNode 11 72 12 [3,5,1,0,10,4,11,7,0,2] [] [] t177658 = true := by
  dsimp only [t177658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203608_ok,t203609_ok,t203610_ok]
  decide +kernel
def t177657 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t177657_ok : checkTreeNode 11 72 12 [3,5,1,11,10,4,0,7,0,2] [] [] t177657 = true := by
  decide +kernel
def t177656 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177656_ok : checkTreeNode 11 72 12 [3,5,1,0,10,4,0,7,0,2] [11] [] t177656 = true := by
  decide +kernel
def t177655 : CertTree := (.conflictDup 5 7 7 10)
theorem t177655_ok : checkTreeNode 11 72 12 [3,0,1,8,4,11,6,10,5,2] [] [] t177655 = true := by
  decide +kernel
def t177654 : CertTree := (.conflictDup 0 3 7 9)
theorem t177654_ok : checkTreeNode 11 72 12 [3,11,1,8,4,0,6,10,5,2] [] [] t177654 = true := by
  decide +kernel
def t177653 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t177653_ok : checkTreeNode 11 72 12 [3,0,1,8,4,0,6,10,5,2] [11] [] t177653 = true := by
  decide +kernel
def t177652 : CertTree := (.advance 0 3 t203607)
theorem t177652_ok : checkTreeNode 11 72 12 [3,8,1,0,4,0,6,10,5,2] [] [] t177652 = true := by
  dsimp only [t177652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203607_ok]
  decide +kernel
def t177651 : CertTree := (.advance 0 3 t203606)
theorem t177651_ok : checkTreeNode 11 72 12 [3,8,1,0,4,10,6,0,5,2] [] [] t177651 = true := by
  dsimp only [t177651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203606_ok]
  decide +kernel
def t177650 : CertTree := (.advance 0 3 t203605)
theorem t177650_ok : checkTreeNode 11 72 12 [3,8,1,0,4,6,0,0,5,2] [] [] t177650 = true := by
  dsimp only [t177650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203605_ok]
  decide +kernel
def t177649 : CertTree := (.conflictDup 6 8 8 10)
theorem t177649_ok : checkTreeNode 11 72 12 [3,6,1,0,4,0,8,5,11,2] [] [] t177649 = true := by
  decide +kernel
def t177648 : CertTree := (.branch false t203602 [(3,t203603),(8,t203604)])
theorem t177648_ok : checkTreeNode 11 72 12 [3,6,1,0,4,11,8,5,0,2] [] [] t177648 = true := by
  dsimp only [t177648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203602_ok,t203603_ok,t203604_ok]
  decide +kernel
def t177647 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177647_ok : checkTreeNode 11 72 12 [3,6,1,11,4,0,8,5,0,2] [] [] t177647 = true := by
  decide +kernel
def t177646 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177646_ok : checkTreeNode 11 72 12 [3,6,1,0,4,0,8,5,0,2] [11] [] t177646 = true := by
  decide +kernel
def t177645 : CertTree := (.advance 4 6 t203601)
theorem t177645_ok : checkTreeNode 11 72 12 [3,6,1,0,4,8,0,5,11,2] [] [] t177645 = true := by
  dsimp only [t177645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203601_ok]
  decide +kernel
def t177644 : CertTree := (.advance 4 6 t203600)
theorem t177644_ok : checkTreeNode 11 72 12 [3,6,1,0,4,8,11,5,0,2] [] [] t177644 = true := by
  dsimp only [t177644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203600_ok]
  decide +kernel
def t177643 : CertTree := (.conflictDup 2 4 4 6)
theorem t177643_ok : checkTreeNode 11 72 12 [3,6,1,11,4,8,0,5,0,2] [] [] t177643 = true := by
  decide +kernel
def t177642 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177642_ok : checkTreeNode 11 72 12 [3,6,1,0,4,8,0,5,0,2] [11] [] t177642 = true := by
  decide +kernel
def t177641 : CertTree := (.conflictDup 6 8 8 10)
theorem t177641_ok : checkTreeNode 11 72 12 [3,6,1,0,4,0,5,8,11,2] [] [] t177641 = true := by
  decide +kernel
def t177640 : CertTree := (.branch false t203597 [(3,t203598),(8,t203599)])
theorem t177640_ok : checkTreeNode 11 72 12 [3,6,1,0,4,11,5,8,0,2] [] [] t177640 = true := by
  dsimp only [t177640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203597_ok,t203598_ok,t203599_ok]
  decide +kernel
def t177639 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177639_ok : checkTreeNode 11 72 12 [3,6,1,11,4,0,5,8,0,2] [] [] t177639 = true := by
  decide +kernel
def t177638 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177638_ok : checkTreeNode 11 72 12 [3,6,1,0,4,0,5,8,0,2] [11] [] t177638 = true := by
  decide +kernel
def t143547 : CertTree := (.branch false t177671 [(1,t177672),(4,t177673)])
theorem t143547_ok : checkTreeNode 11 72 11 [3,0,1,5,0,4,10,8,7,2] [] [] t143547 = true := by
  dsimp only [t143547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177671_ok,t177672_ok,t177673_ok]
  decide +kernel
def t143546 : CertTree := (.conflictDup 3 5 7 9)
theorem t143546_ok : checkTreeNode 11 72 11 [3,0,1,5,10,4,0,8,7,2] [] [] t143546 = true := by
  decide +kernel
def t143545 : CertTree := (.dual 4 [(1,p 0xf1ce61a2948),(1,p 0x3c7398294a)] [])
theorem t143545_ok : checkTreeNode 11 72 11 [3,10,1,5,0,4,0,8,7,2] [] [] t143545 = true := by
  decide +kernel
def t143544 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143544_ok : checkTreeNode 11 72 11 [3,0,1,5,0,4,0,8,7,2] [10] [] t143544 = true := by
  decide +kernel
def t143543 : CertTree := (.branch false t177668 [(1,t177669),(4,t177670)])
theorem t143543_ok : checkTreeNode 11 72 11 [3,0,1,5,0,4,8,10,7,2] [] [] t143543 = true := by
  dsimp only [t143543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177668_ok,t177669_ok,t177670_ok]
  decide +kernel
def t143542 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143542_ok : checkTreeNode 11 72 11 [3,0,1,5,10,4,8,0,7,2] [] [] t143542 = true := by
  decide +kernel
def t143541 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t143541_ok : checkTreeNode 11 72 11 [3,10,1,5,0,4,8,0,7,2] [] [] t143541 = true := by
  decide +kernel
def t143540 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143540_ok : checkTreeNode 11 72 11 [3,0,1,5,0,4,8,0,7,2] [10] [] t143540 = true := by
  decide +kernel
def t143539 : CertTree := (.branch false t177664 [(3,t177665),(4,t177666),(6,t177667)])
theorem t143539_ok : checkTreeNode 11 72 11 [3,5,1,0,0,4,0,7,10,2] [] [] t143539 = true := by
  dsimp only [t143539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177664_ok,t177665_ok,t177666_ok,t177667_ok]
  decide +kernel
def t143538 : CertTree := (.branch false t177660 [(3,t177661),(4,t177662),(8,t177663)])
theorem t143538_ok : checkTreeNode 11 72 11 [3,5,1,0,0,4,10,7,0,2] [] [] t143538 = true := by
  dsimp only [t143538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177660_ok,t177661_ok,t177662_ok,t177663_ok]
  decide +kernel
def t143537 : CertTree := (.branch false t177656 [(3,t177657),(6,t177658),(8,t177659)])
theorem t143537_ok : checkTreeNode 11 72 11 [3,5,1,0,10,4,0,7,0,2] [] [] t143537 = true := by
  dsimp only [t143537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177656_ok,t177657_ok,t177658_ok,t177659_ok]
  decide +kernel
def t143536 : CertTree := (.dual 10000 [(769,p 0x2a525044839878c520628c2944),(385,p 0xa94941120e61a2948),(961,p 0x2a5250448398314a),(385,p 0x2a52503c7398314a)] [])
theorem t143536_ok : checkTreeNode 11 72 11 [3,5,1,10,0,4,0,7,0,2] [] [] t143536 = true := by
  decide +kernel
def t143535 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t143535_ok : checkTreeNode 11 72 11 [3,5,1,0,0,4,0,7,0,2] [10] [] t143535 = true := by
  decide +kernel
def t143534 : CertTree := (.branch false t177653 [(1,t177654),(5,t177655)])
theorem t143534_ok : checkTreeNode 11 72 11 [3,0,1,8,4,0,6,10,5,2] [] [] t143534 = true := by
  dsimp only [t143534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177653_ok,t177654_ok,t177655_ok]
  decide +kernel
def t143533 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143533_ok : checkTreeNode 11 72 11 [3,0,1,8,4,10,6,0,5,2] [] [] t143533 = true := by
  decide +kernel
def t143532 : CertTree := (.conflictDup 0 2 2 5)
theorem t143532_ok : checkTreeNode 11 72 11 [3,10,1,8,4,0,6,0,5,2] [] [] t143532 = true := by
  decide +kernel
def t143531 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143531_ok : checkTreeNode 11 72 11 [3,0,1,8,4,0,6,0,5,2] [10] [] t143531 = true := by
  decide +kernel
def t143530 : CertTree := (.advance 0 2 t177652)
theorem t143530_ok : checkTreeNode 11 72 11 [3,8,1,0,4,0,6,10,5,2] [] [] t143530 = true := by
  dsimp only [t143530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177652_ok]
  decide +kernel
def t143529 : CertTree := (.advance 0 2 t177651)
theorem t143529_ok : checkTreeNode 11 72 11 [3,8,1,0,4,10,6,0,5,2] [] [] t143529 = true := by
  dsimp only [t143529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177651_ok]
  decide +kernel
def t143528 : CertTree := (.conflictDup 0 2 2 4)
theorem t143528_ok : checkTreeNode 11 72 11 [3,8,1,10,4,0,6,0,5,2] [] [] t143528 = true := by
  decide +kernel
def t143527 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t143527_ok : checkTreeNode 11 72 11 [3,8,1,0,4,0,6,0,5,2] [10] [] t143527 = true := by
  decide +kernel
def t143526 : CertTree := (.advance 0 2 t177650)
theorem t143526_ok : checkTreeNode 11 72 11 [3,8,1,0,4,6,0,0,5,2] [] [] t143526 = true := by
  dsimp only [t143526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177650_ok]
  decide +kernel
def t143525 : CertTree := (.branch false t177646 [(3,t177647),(5,t177648),(8,t177649)])
theorem t143525_ok : checkTreeNode 11 72 11 [3,6,1,0,4,0,8,5,0,2] [] [] t143525 = true := by
  dsimp only [t143525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177646_ok,t177647_ok,t177648_ok,t177649_ok]
  decide +kernel
def t143524 : CertTree := (.branch false t177642 [(3,t177643),(6,t177644),(8,t177645)])
theorem t143524_ok : checkTreeNode 11 72 11 [3,6,1,0,4,8,0,5,0,2] [] [] t143524 = true := by
  dsimp only [t143524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177642_ok,t177643_ok,t177644_ok,t177645_ok]
  decide +kernel
def t143523 : CertTree := (.branch false t177638 [(3,t177639),(5,t177640),(8,t177641)])
theorem t143523_ok : checkTreeNode 11 72 11 [3,6,1,0,4,0,5,8,0,2] [] [] t143523 = true := by
  dsimp only [t143523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177638_ok,t177639_ok,t177640_ok,t177641_ok]
  decide +kernel
def t104157 : CertTree := (.branch false t143544 [(1,t143545),(4,t143546),(6,t143547)])
theorem t104157_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,0,8,7,2] [] [] t104157 = true := by
  dsimp only [t104157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143544_ok,t143545_ok,t143546_ok,t143547_ok]
  decide +kernel
def t104156 : CertTree := (.branch false t143540 [(1,t143541),(4,t143542),(7,t143543)])
theorem t104156_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,8,0,7,2] [] [] t104156 = true := by
  dsimp only [t104156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143540_ok,t143541_ok,t143542_ok,t143543_ok]
  decide +kernel
def t104155 : CertTree := (.dual 10002 [(1667,p 0x1a314818a3122082)] [])
theorem t104155_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,9,7,8,2] [] [] t104155 = true := by
  decide +kernel
def t104154 : CertTree := (.conflictDup 2 5 7 9)
theorem t104154_ok : checkTreeNode 11 72 10 [3,0,1,5,9,4,0,7,8,2] [] [] t104154 = true := by
  decide +kernel
def t104153 : CertTree := (.conflictDup 1 3 8 10)
theorem t104153_ok : checkTreeNode 11 72 10 [3,9,1,5,0,4,0,7,8,2] [] [] t104153 = true := by
  decide +kernel
def t104152 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104152_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,0,7,8,2] [9] [] t104152 = true := by
  decide +kernel
def t104151 : CertTree := (.dual 10002 [(1667,p 0x1a314818a3122082)] [])
theorem t104151_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,7,9,8,2] [] [] t104151 = true := by
  decide +kernel
def t104150 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104150_ok : checkTreeNode 11 72 10 [3,0,1,5,9,4,7,0,8,2] [] [] t104150 = true := by
  decide +kernel
def t104149 : CertTree := (.conflictDup 1 3 8 10)
theorem t104149_ok : checkTreeNode 11 72 10 [3,9,1,5,0,4,7,0,8,2] [] [] t104149 = true := by
  decide +kernel
def t104148 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104148_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,7,0,8,2] [9] [] t104148 = true := by
  decide +kernel
def t104147 : CertTree := (.conflictDup 5 7 8 10)
theorem t104147_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,7,8,9,2] [] [] t104147 = true := by
  decide +kernel
def t104146 : CertTree := (.conflictDup 2 5 6 8)
theorem t104146_ok : checkTreeNode 11 72 10 [3,0,1,5,9,4,7,8,0,2] [] [] t104146 = true := by
  decide +kernel
def t104145 : CertTree := (.conflictDup 1 4 6 8)
theorem t104145_ok : checkTreeNode 11 72 10 [3,9,1,5,0,4,7,8,0,2] [] [] t104145 = true := by
  decide +kernel
def t104144 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t104144_ok : checkTreeNode 11 72 10 [3,0,1,5,0,4,7,8,0,2] [9] [] t104144 = true := by
  decide +kernel
def t104143 : CertTree := (.branch false t143535 [(3,t143536),(4,t143537),(6,t143538),(8,t143539)])
theorem t104143_ok : checkTreeNode 11 72 10 [3,5,1,0,0,4,0,7,0,2] [] [] t104143 = true := by
  dsimp only [t104143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143535_ok,t143536_ok,t143537_ok,t143538_ok,t143539_ok]
  decide +kernel
def t104142 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104142_ok : checkTreeNode 11 72 10 [3,0,1,0,4,8,9,6,5,2] [] [] t104142 = true := by
  decide +kernel
def t104141 : CertTree := (.conflictDup 3 5 7 10)
theorem t104141_ok : checkTreeNode 11 72 10 [3,0,1,9,4,8,0,6,5,2] [] [] t104141 = true := by
  decide +kernel
def t104140 : CertTree := (.conflictDup 0 3 7 10)
theorem t104140_ok : checkTreeNode 11 72 10 [3,9,1,0,4,8,0,6,5,2] [] [] t104140 = true := by
  decide +kernel
def t104139 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104139_ok : checkTreeNode 11 72 10 [3,0,1,0,4,8,0,6,5,2] [9] [] t104139 = true := by
  decide +kernel
def t104138 : CertTree := (.conflictDup 5 7 7 9)
theorem t104138_ok : checkTreeNode 11 72 10 [3,0,1,0,4,8,6,9,5,2] [] [] t104138 = true := by
  decide +kernel
def t104137 : CertTree := (.conflictDup 2 5 5 7)
theorem t104137_ok : checkTreeNode 11 72 10 [3,0,1,9,4,8,6,0,5,2] [] [] t104137 = true := by
  decide +kernel
def t104136 : CertTree := (.conflictDup 0 2 4 6)
theorem t104136_ok : checkTreeNode 11 72 10 [3,9,1,0,4,8,6,0,5,2] [] [] t104136 = true := by
  decide +kernel
def t104135 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104135_ok : checkTreeNode 11 72 10 [3,0,1,0,4,8,6,0,5,2] [9] [] t104135 = true := by
  decide +kernel
def t104134 : CertTree := (.branch false t143531 [(1,t143532),(5,t143533),(7,t143534)])
theorem t104134_ok : checkTreeNode 11 72 10 [3,0,1,8,4,0,6,0,5,2] [] [] t104134 = true := by
  dsimp only [t104134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143531_ok,t143532_ok,t143533_ok,t143534_ok]
  decide +kernel
def t104133 : CertTree := (.branch false t143527 [(3,t143528),(5,t143529),(7,t143530)])
theorem t104133_ok : checkTreeNode 11 72 10 [3,8,1,0,4,0,6,0,5,2] [] [] t104133 = true := by
  dsimp only [t104133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143527_ok,t143528_ok,t143529_ok,t143530_ok]
  decide +kernel
def t104132 : CertTree := (.conflictDup 5 7 7 10)
theorem t104132_ok : checkTreeNode 11 72 10 [3,0,1,0,4,6,9,8,5,2] [] [] t104132 = true := by
  decide +kernel
def t104131 : CertTree := (.conflictDup 3 5 7 9)
theorem t104131_ok : checkTreeNode 11 72 10 [3,0,1,9,4,6,0,8,5,2] [] [] t104131 = true := by
  decide +kernel
def t104130 : CertTree := (.conflictDup 0 3 7 9)
theorem t104130_ok : checkTreeNode 11 72 10 [3,9,1,0,4,6,0,8,5,2] [] [] t104130 = true := by
  decide +kernel
def t104129 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104129_ok : checkTreeNode 11 72 10 [3,0,1,0,4,6,0,8,5,2] [9] [] t104129 = true := by
  decide +kernel
def t104128 : CertTree := (.conflictDup 5 7 7 9)
theorem t104128_ok : checkTreeNode 11 72 10 [3,0,1,0,4,6,8,9,5,2] [] [] t104128 = true := by
  decide +kernel
def t104127 : CertTree := (.conflictDup 2 5 5 7)
theorem t104127_ok : checkTreeNode 11 72 10 [3,0,1,9,4,6,8,0,5,2] [] [] t104127 = true := by
  decide +kernel
def t104126 : CertTree := (.conflictDup 1 3 4 6)
theorem t104126_ok : checkTreeNode 11 72 10 [3,9,1,0,4,6,8,0,5,2] [] [] t104126 = true := by
  decide +kernel
def t104125 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104125_ok : checkTreeNode 11 72 10 [3,0,1,0,4,6,8,0,5,2] [9] [] t104125 = true := by
  decide +kernel
def t104124 : CertTree := (.advance 4 6 t143526)
theorem t104124_ok : checkTreeNode 11 72 10 [3,8,1,0,4,6,0,0,5,2] [] [] t104124 = true := by
  dsimp only [t104124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143526_ok]
  decide +kernel
def t104123 : CertTree := (.advance 0 3 t143525)
theorem t104123_ok : checkTreeNode 11 72 10 [3,6,1,0,4,0,8,5,0,2] [] [] t104123 = true := by
  dsimp only [t104123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143525_ok]
  decide +kernel
def t104122 : CertTree := (.advance 0 3 t143524)
theorem t104122_ok : checkTreeNode 11 72 10 [3,6,1,0,4,8,0,5,0,2] [] [] t104122 = true := by
  dsimp only [t104122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143524_ok]
  decide +kernel
def t104121 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104121_ok : checkTreeNode 11 72 10 [3,0,1,0,4,7,5,9,6,2] [] [] t104121 = true := by
  decide +kernel
def t104120 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104120_ok : checkTreeNode 11 72 10 [3,0,1,9,4,7,5,0,6,2] [] [] t104120 = true := by
  decide +kernel
def t104119 : CertTree := (.conflictDup 0 2 5 7)
theorem t104119_ok : checkTreeNode 11 72 10 [3,9,1,0,4,7,5,0,6,2] [] [] t104119 = true := by
  decide +kernel
def t104118 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104118_ok : checkTreeNode 11 72 10 [3,0,1,0,4,7,5,0,6,2] [9] [] t104118 = true := by
  decide +kernel
def t104117 : CertTree := (.advance 0 3 t143523)
theorem t104117_ok : checkTreeNode 11 72 10 [3,6,1,0,4,0,5,8,0,2] [] [] t104117 = true := by
  dsimp only [t104117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143523_ok]
  decide +kernel
def t65126 : CertTree := (.advance 8 10 t104157)
theorem t65126_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,0,8,7,2] [] [] t65126 = true := by
  dsimp only [t65126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104157_ok]
  decide +kernel
def t65125 : CertTree := (.advance 8 10 t104156)
theorem t65125_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,8,0,7,2] [] [] t65125 = true := by
  dsimp only [t65125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104156_ok]
  decide +kernel
def t65124 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t65124_ok : checkTreeNode 11 72 9 [3,0,1,5,8,4,0,0,7,2] [] [] t65124 = true := by
  decide +kernel
def t65123 : CertTree := (.conflictDup 1 3 8 10)
theorem t65123_ok : checkTreeNode 11 72 9 [3,8,1,5,0,4,0,0,7,2] [] [] t65123 = true := by
  decide +kernel
def t65122 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65122_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,0,0,7,2] [8] [] t65122 = true := by
  decide +kernel
def t65121 : CertTree := (.branch false t104152 [(1,t104153),(4,t104154),(6,t104155)])
theorem t65121_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,0,7,8,2] [] [] t65121 = true := by
  dsimp only [t65121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104152_ok,t104153_ok,t104154_ok,t104155_ok]
  decide +kernel
def t65120 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t65120_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,8,7,0,2] [] [] t65120 = true := by
  decide +kernel
def t65119 : CertTree := (.dual 10002 [(53,p 0x54a4a0a92730739439c81ce31a3082),(1210,p 0x1529282a41cc1ce5122082),(53,p 0x1529282641cc1ce5122082),(263,p 0xa94940f1ce6122082),(158,p 0x52521ce70a1082),(316,p 0x4a52)] [])
theorem t65119_ok : checkTreeNode 11 72 9 [3,0,1,5,8,4,0,7,0,2] [] [] t65119 = true := by
  decide +kernel
def t65118 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65118_ok : checkTreeNode 11 72 9 [3,8,1,5,0,4,0,7,0,2] [] [] t65118 = true := by
  decide +kernel
def t65117 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t65117_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,0,7,0,2] [8] [] t65117 = true := by
  decide +kernel
def t65116 : CertTree := (.branch false t104148 [(1,t104149),(4,t104150),(7,t104151)])
theorem t65116_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,7,0,8,2] [] [] t65116 = true := by
  dsimp only [t65116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104148_ok,t104149_ok,t104150_ok,t104151_ok]
  decide +kernel
def t65115 : CertTree := (.branch false t104144 [(1,t104145),(4,t104146),(8,t104147)])
theorem t65115_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,7,8,0,2] [] [] t65115 = true := by
  dsimp only [t65115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104144_ok,t104145_ok,t104146_ok,t104147_ok]
  decide +kernel
def t65114 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t65114_ok : checkTreeNode 11 72 9 [3,0,1,5,8,4,7,0,0,2] [] [] t65114 = true := by
  decide +kernel
def t65113 : CertTree := (.conflictDup 0 2 5 7)
theorem t65113_ok : checkTreeNode 11 72 9 [3,8,1,5,0,4,7,0,0,2] [] [] t65113 = true := by
  decide +kernel
def t65112 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65112_ok : checkTreeNode 11 72 9 [3,0,1,5,0,4,7,0,0,2] [8] [] t65112 = true := by
  decide +kernel
def t65111 : CertTree := (.advance 0 3 t104143)
theorem t65111_ok : checkTreeNode 11 72 9 [3,5,1,0,0,4,0,7,0,2] [] [] t65111 = true := by
  dsimp only [t65111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104143_ok]
  decide +kernel
def t65110 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t65110_ok : checkTreeNode 11 72 9 [3,0,1,0,4,0,8,6,5,2] [] [] t65110 = true := by
  decide +kernel
def t65109 : CertTree := (.branch false t104139 [(1,t104140),(3,t104141),(6,t104142)])
theorem t65109_ok : checkTreeNode 11 72 9 [3,0,1,0,4,8,0,6,5,2] [] [] t65109 = true := by
  dsimp only [t65109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104139_ok,t104140_ok,t104141_ok,t104142_ok]
  decide +kernel
def t65108 : CertTree := (.conflictDup 2 5 7 10)
theorem t65108_ok : checkTreeNode 11 72 9 [3,0,1,8,4,0,0,6,5,2] [] [] t65108 = true := by
  decide +kernel
def t65107 : CertTree := (.conflictDup 0 2 7 9)
theorem t65107_ok : checkTreeNode 11 72 9 [3,8,1,0,4,0,0,6,5,2] [] [] t65107 = true := by
  decide +kernel
def t65106 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65106_ok : checkTreeNode 11 72 9 [3,0,1,0,4,0,0,6,5,2] [8] [] t65106 = true := by
  decide +kernel
def t65105 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t65105_ok : checkTreeNode 11 72 9 [3,0,1,0,4,0,6,8,5,2] [] [] t65105 = true := by
  decide +kernel
def t65104 : CertTree := (.branch false t104135 [(1,t104136),(3,t104137),(7,t104138)])
theorem t65104_ok : checkTreeNode 11 72 9 [3,0,1,0,4,8,6,0,5,2] [] [] t65104 = true := by
  dsimp only [t65104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104135_ok,t104136_ok,t104137_ok,t104138_ok]
  decide +kernel
def t65103 : CertTree := (.advance 2 4 t104134)
theorem t65103_ok : checkTreeNode 11 72 9 [3,0,1,8,4,0,6,0,5,2] [] [] t65103 = true := by
  dsimp only [t65103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104134_ok]
  decide +kernel
def t65102 : CertTree := (.advance 1 3 t104133)
theorem t65102_ok : checkTreeNode 11 72 9 [3,8,1,0,4,0,6,0,5,2] [] [] t65102 = true := by
  dsimp only [t65102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104133_ok]
  decide +kernel
def t65101 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t65101_ok : checkTreeNode 11 72 9 [3,0,1,0,4,0,6,0,5,2] [8] [] t65101 = true := by
  decide +kernel
def t65100 : CertTree := (.branch false t104129 [(1,t104130),(3,t104131),(6,t104132)])
theorem t65100_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,0,8,5,2] [] [] t65100 = true := by
  dsimp only [t65100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104129_ok,t104130_ok,t104131_ok,t104132_ok]
  decide +kernel
def t65099 : CertTree := (.branch false t104125 [(1,t104126),(3,t104127),(7,t104128)])
theorem t65099_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,8,0,5,2] [] [] t65099 = true := by
  dsimp only [t65099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104125_ok,t104126_ok,t104127_ok,t104128_ok]
  decide +kernel
def t65098 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t65098_ok : checkTreeNode 11 72 9 [3,0,1,8,4,6,0,0,5,2] [] [] t65098 = true := by
  decide +kernel
def t65097 : CertTree := (.advance 1 3 t104124)
theorem t65097_ok : checkTreeNode 11 72 9 [3,8,1,0,4,6,0,0,5,2] [] [] t65097 = true := by
  dsimp only [t65097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104124_ok]
  decide +kernel
def t65096 : CertTree := (.dual 13 [(1,p 0x55528e610728f1883162882),(1,p 0xa9e39cc14840e1882)] [])
theorem t65096_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,0,0,5,2] [8] [] t65096 = true := by
  decide +kernel
def t65095 : CertTree := (.conflictDup 5 7 7 10)
theorem t65095_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,8,5,7,2] [] [] t65095 = true := by
  decide +kernel
def t65094 : CertTree := (.conflictDup 2 4 8 10)
theorem t65094_ok : checkTreeNode 11 72 9 [3,0,1,8,4,6,0,5,7,2] [] [] t65094 = true := by
  decide +kernel
def t65093 : CertTree := (.conflictDup 1 3 8 10)
theorem t65093_ok : checkTreeNode 11 72 9 [3,8,1,0,4,6,0,5,7,2] [] [] t65093 = true := by
  decide +kernel
def t65092 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65092_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,0,5,7,2] [8] [] t65092 = true := by
  decide +kernel
def t65091 : CertTree := (.conflictDup 0 3 8 10)
theorem t65091_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,0,5,8,2] [] [] t65091 = true := by
  decide +kernel
def t65090 : CertTree := (.advance 0 2 t104123)
theorem t65090_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,8,5,0,2] [] [] t65090 = true := by
  dsimp only [t65090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104123_ok]
  decide +kernel
def t65089 : CertTree := (.advance 0 2 t104122)
theorem t65089_ok : checkTreeNode 11 72 9 [3,6,1,0,4,8,0,5,0,2] [] [] t65089 = true := by
  dsimp only [t65089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104122_ok]
  decide +kernel
def t65088 : CertTree := (.conflictDup 0 2 2 4)
theorem t65088_ok : checkTreeNode 11 72 9 [3,6,1,8,4,0,0,5,0,2] [] [] t65088 = true := by
  decide +kernel
def t65087 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65087_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,0,5,0,2] [8] [] t65087 = true := by
  decide +kernel
def t65086 : CertTree := (.branch false t104118 [(1,t104119),(3,t104120),(7,t104121)])
theorem t65086_ok : checkTreeNode 11 72 9 [3,0,1,0,4,7,5,0,6,2] [] [] t65086 = true := by
  dsimp only [t65086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104118_ok,t104119_ok,t104120_ok,t104121_ok]
  decide +kernel
def t65085 : CertTree := (.conflictDup 4 7 7 9)
theorem t65085_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,5,8,7,2] [] [] t65085 = true := by
  decide +kernel
def t65084 : CertTree := (.conflictDup 2 4 8 10)
theorem t65084_ok : checkTreeNode 11 72 9 [3,0,1,8,4,6,5,0,7,2] [] [] t65084 = true := by
  decide +kernel
def t65083 : CertTree := (.conflictDup 1 3 8 10)
theorem t65083_ok : checkTreeNode 11 72 9 [3,8,1,0,4,6,5,0,7,2] [] [] t65083 = true := by
  decide +kernel
def t65082 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t65082_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,5,0,7,2] [8] [] t65082 = true := by
  decide +kernel
def t65081 : CertTree := (.conflictDup 0 3 8 10)
theorem t65081_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,5,0,8,2] [] [] t65081 = true := by
  decide +kernel
def t65080 : CertTree := (.advance 0 2 t104117)
theorem t65080_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,5,8,0,2] [] [] t65080 = true := by
  dsimp only [t65080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104117_ok]
  decide +kernel
def t65079 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t65079_ok : checkTreeNode 11 72 9 [3,6,1,0,4,8,5,0,0,2] [] [] t65079 = true := by
  decide +kernel
def t65078 : CertTree := (.conflictDup 0 2 2 4)
theorem t65078_ok : checkTreeNode 11 72 9 [3,6,1,8,4,0,5,0,0,2] [] [] t65078 = true := by
  decide +kernel
def t65077 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65077_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,5,0,0,2] [8] [] t65077 = true := by
  decide +kernel
def t34128 : CertTree := (.branch false t65122 [(1,t65123),(4,t65124),(6,t65125),(7,t65126)])
theorem t34128_ok : checkTreeNode 11 72 8 [3,0,1,5,0,4,0,0,7,2] [] [] t34128 = true := by
  dsimp only [t34128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65122_ok,t65123_ok,t65124_ok,t65125_ok,t65126_ok]
  decide +kernel
def t34127 : CertTree := (.branch false t65117 [(1,t65118),(4,t65119),(6,t65120),(8,t65121)])
theorem t34127_ok : checkTreeNode 11 72 8 [3,0,1,5,0,4,0,7,0,2] [] [] t34127 = true := by
  dsimp only [t34127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65117_ok,t65118_ok,t65119_ok,t65120_ok,t65121_ok]
  decide +kernel
def t34126 : CertTree := (.branch false t65112 [(1,t65113),(4,t65114),(7,t65115),(8,t65116)])
theorem t34126_ok : checkTreeNode 11 72 8 [3,0,1,5,0,4,7,0,0,2] [] [] t34126 = true := by
  dsimp only [t34126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65112_ok,t65113_ok,t65114_ok,t65115_ok,t65116_ok]
  decide +kernel
def t34125 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34125_ok : checkTreeNode 11 72 8 [3,0,1,5,7,4,0,0,0,2] [] [] t34125 = true := by
  decide +kernel
def t34124 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34124_ok : checkTreeNode 11 72 8 [3,7,1,5,0,4,0,0,0,2] [] [] t34124 = true := by
  decide +kernel
def t34123 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t34123_ok : checkTreeNode 11 72 8 [3,0,1,5,0,4,0,0,0,2] [7] [] t34123 = true := by
  decide +kernel
def t34122 : CertTree := (.conflictDup 0 3 8 10)
theorem t34122_ok : checkTreeNode 11 72 8 [3,5,1,0,0,4,0,0,7,2] [] [] t34122 = true := by
  decide +kernel
def t34121 : CertTree := (.advance 0 2 t65111)
theorem t34121_ok : checkTreeNode 11 72 8 [3,5,1,0,0,4,0,7,0,2] [] [] t34121 = true := by
  dsimp only [t34121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65111_ok]
  decide +kernel
def t34120 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t34120_ok : checkTreeNode 11 72 8 [3,5,1,0,0,4,7,0,0,2] [] [] t34120 = true := by
  decide +kernel
def t34119 : CertTree := (.dual 2 [(1,p 0x5511ce7122106),(1,p 0x2239ce)] [])
theorem t34119_ok : checkTreeNode 11 72 8 [3,5,1,0,7,4,0,0,0,2] [] [] t34119 = true := by
  decide +kernel
def t34118 : CertTree := (.conflictDup 0 2 2 4)
theorem t34118_ok : checkTreeNode 11 72 8 [3,5,1,7,0,4,0,0,0,2] [] [] t34118 = true := by
  decide +kernel
def t34117 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t34117_ok : checkTreeNode 11 72 8 [3,5,1,0,0,4,0,0,0,2] [7] [] t34117 = true := by
  decide +kernel
def t34116 : CertTree := (.branch false t65106 [(1,t65107),(3,t65108),(5,t65109),(6,t65110)])
theorem t34116_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,0,6,5,2] [] [] t34116 = true := by
  dsimp only [t34116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65106_ok,t65107_ok,t65108_ok,t65109_ok,t65110_ok]
  decide +kernel
def t34115 : CertTree := (.branch false t65101 [(1,t65102),(3,t65103),(5,t65104),(7,t65105)])
theorem t34115_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,6,0,5,2] [] [] t34115 = true := by
  dsimp only [t34115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65101_ok,t65102_ok,t65103_ok,t65104_ok,t65105_ok]
  decide +kernel
def t34114 : CertTree := (.branch false t65096 [(1,t65097),(3,t65098),(6,t65099),(7,t65100)])
theorem t34114_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,0,0,5,2] [] [] t34114 = true := by
  dsimp only [t34114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65096_ok,t65097_ok,t65098_ok,t65099_ok,t65100_ok]
  decide +kernel
def t34113 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t34113_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,7,5,6,2] [] [] t34113 = true := by
  decide +kernel
def t34112 : CertTree := (.conflictDup 4 6 7 9)
theorem t34112_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,0,5,6,2] [] [] t34112 = true := by
  decide +kernel
def t34111 : CertTree := (.conflictDup 2 4 8 10)
theorem t34111_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,0,5,6,2] [] [] t34111 = true := by
  decide +kernel
def t34110 : CertTree := (.conflictDup 1 3 8 10)
theorem t34110_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,0,5,6,2] [] [] t34110 = true := by
  decide +kernel
def t34109 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34109_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,0,5,6,2] [7] [] t34109 = true := by
  decide +kernel
def t34108 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t34108_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,6,5,7,2] [] [] t34108 = true := by
  decide +kernel
def t34107 : CertTree := (.conflictDup 4 6 6 8)
theorem t34107_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,6,5,0,2] [] [] t34107 = true := by
  decide +kernel
def t34106 : CertTree := (.conflictDup 3 5 6 8)
theorem t34106_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,6,5,0,2] [] [] t34106 = true := by
  decide +kernel
def t34105 : CertTree := (.conflictDup 0 3 6 8)
theorem t34105_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,6,5,0,2] [] [] t34105 = true := by
  decide +kernel
def t34104 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34104_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,6,5,0,2] [7] [] t34104 = true := by
  decide +kernel
def t34103 : CertTree := (.branch false t65092 [(1,t65093),(3,t65094),(6,t65095)])
theorem t34103_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,0,5,7,2] [] [] t34103 = true := by
  dsimp only [t34103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65092_ok,t65093_ok,t65094_ok,t65095_ok]
  decide +kernel
def t34102 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t34102_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,7,5,0,2] [] [] t34102 = true := by
  decide +kernel
def t34101 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34101_ok : checkTreeNode 11 72 8 [3,0,1,7,4,6,0,5,0,2] [] [] t34101 = true := by
  decide +kernel
def t34100 : CertTree := (.conflictDup 0 2 4 6)
theorem t34100_ok : checkTreeNode 11 72 8 [3,7,1,0,4,6,0,5,0,2] [] [] t34100 = true := by
  decide +kernel
def t34099 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34099_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,0,5,0,2] [7] [] t34099 = true := by
  decide +kernel
def t34098 : CertTree := (.branch false t65087 [(3,t65088),(5,t65089),(6,t65090),(8,t65091)])
theorem t34098_ok : checkTreeNode 11 72 8 [3,6,1,0,4,0,0,5,0,2] [] [] t34098 = true := by
  dsimp only [t34098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65087_ok,t65088_ok,t65089_ok,t65090_ok,t65091_ok]
  decide +kernel
def t34097 : CertTree := (.dual 10000 [(833,p 0x890628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t34097_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,5,7,6,2] [] [] t34097 = true := by
  decide +kernel
def t34096 : CertTree := (.advance 8 10 t65086)
theorem t34096_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,5,0,6,2] [] [] t34096 = true := by
  dsimp only [t34096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65086_ok]
  decide +kernel
def t34095 : CertTree := (.conflictDup 2 4 8 10)
theorem t34095_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,5,0,6,2] [] [] t34095 = true := by
  decide +kernel
def t34094 : CertTree := (.conflictDup 1 3 8 10)
theorem t34094_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,5,0,6,2] [] [] t34094 = true := by
  decide +kernel
def t34093 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34093_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,5,0,6,2] [7] [] t34093 = true := by
  decide +kernel
def t34092 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t34092_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,5,6,7,2] [] [] t34092 = true := by
  decide +kernel
def t34091 : CertTree := (.conflictDup 4 6 6 8)
theorem t34091_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,5,6,0,2] [] [] t34091 = true := by
  decide +kernel
def t34090 : CertTree := (.conflictDup 3 5 6 8)
theorem t34090_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,5,6,0,2] [] [] t34090 = true := by
  decide +kernel
def t34089 : CertTree := (.conflictDup 0 3 6 8)
theorem t34089_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,5,6,0,2] [] [] t34089 = true := by
  decide +kernel
def t34088 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34088_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,5,6,0,2] [7] [] t34088 = true := by
  decide +kernel
def t34087 : CertTree := (.branch false t65082 [(1,t65083),(3,t65084),(7,t65085)])
theorem t34087_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,5,0,7,2] [] [] t34087 = true := by
  dsimp only [t34087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65082_ok,t65083_ok,t65084_ok,t65085_ok]
  decide +kernel
def t34086 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t34086_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,5,7,0,2] [] [] t34086 = true := by
  decide +kernel
def t34085 : CertTree := (.conflictDup 3 5 5 7)
theorem t34085_ok : checkTreeNode 11 72 8 [3,0,1,7,4,6,5,0,0,2] [] [] t34085 = true := by
  decide +kernel
def t34084 : CertTree := (.conflictDup 0 3 5 7)
theorem t34084_ok : checkTreeNode 11 72 8 [3,7,1,0,4,6,5,0,0,2] [] [] t34084 = true := by
  decide +kernel
def t34083 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34083_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,5,0,0,2] [7] [] t34083 = true := by
  decide +kernel
def t34082 : CertTree := (.branch false t65077 [(3,t65078),(5,t65079),(7,t65080),(8,t65081)])
theorem t34082_ok : checkTreeNode 11 72 8 [3,6,1,0,4,0,5,0,0,2] [] [] t34082 = true := by
  dsimp only [t34082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65077_ok,t65078_ok,t65079_ok,t65080_ok,t65081_ok]
  decide +kernel
def t15113 : CertTree := (.branch false t34123 [(1,t34124),(4,t34125),(6,t34126),(7,t34127),(8,t34128)])
theorem t15113_ok : checkTreeNode 11 72 7 [3,0,1,5,0,4,0,0,0,2] [] [] t15113 = true := by
  dsimp only [t15113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34123_ok,t34124_ok,t34125_ok,t34126_ok,t34127_ok,t34128_ok]
  decide +kernel
def t15112 : CertTree := (.branch false t34117 [(3,t34118),(4,t34119),(6,t34120),(7,t34121),(8,t34122)])
theorem t15112_ok : checkTreeNode 11 72 7 [3,5,1,0,0,4,0,0,0,2] [] [] t15112 = true := by
  dsimp only [t15112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34117_ok,t34118_ok,t34119_ok,t34120_ok,t34121_ok,t34122_ok]
  decide +kernel
def t15111 : CertTree := (.advance 8 10 t34116)
theorem t15111_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,6,5,2] [] [] t15111 = true := by
  dsimp only [t15111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34116_ok]
  decide +kernel
def t15110 : CertTree := (.advance 8 10 t34115)
theorem t15110_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,6,0,5,2] [] [] t15110 = true := by
  dsimp only [t15110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34115_ok]
  decide +kernel
def t15109 : CertTree := (.advance 8 10 t34114)
theorem t15109_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,0,0,5,2] [] [] t15109 = true := by
  dsimp only [t15109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34114_ok]
  decide +kernel
def t15108 : CertTree := (.conflictDup 2 4 8 10)
theorem t15108_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,0,0,5,2] [] [] t15108 = true := by
  decide +kernel
def t15107 : CertTree := (.conflictDup 1 3 8 10)
theorem t15107_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,0,0,5,2] [] [] t15107 = true := by
  decide +kernel
def t15106 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15106_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,0,5,2] [6] [] t15106 = true := by
  decide +kernel
def t15105 : CertTree := (.branch false t34109 [(1,t34110),(3,t34111),(5,t34112),(6,t34113)])
theorem t15105_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,5,6,2] [] [] t15105 = true := by
  dsimp only [t15105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34109_ok,t34110_ok,t34111_ok,t34112_ok,t34113_ok]
  decide +kernel
def t15104 : CertTree := (.branch false t34104 [(1,t34105),(3,t34106),(5,t34107),(8,t34108)])
theorem t15104_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,6,5,0,2] [] [] t15104 = true := by
  dsimp only [t15104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34104_ok,t34105_ok,t34106_ok,t34107_ok,t34108_ok]
  decide +kernel
def t15103 : CertTree := (.branch false t34099 [(1,t34100),(3,t34101),(6,t34102),(8,t34103)])
theorem t15103_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,0,5,0,2] [] [] t15103 = true := by
  dsimp only [t15103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34099_ok,t34100_ok,t34101_ok,t34102_ok,t34103_ok]
  decide +kernel
def t15102 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t15102_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,0,5,0,2] [] [] t15102 = true := by
  decide +kernel
def t15101 : CertTree := (.advance 1 3 t34098)
theorem t15101_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,0,5,0,2] [] [] t15101 = true := by
  dsimp only [t15101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34098_ok]
  decide +kernel
def t15100 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t15100_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,5,0,2] [6] [] t15100 = true := by
  decide +kernel
def t15099 : CertTree := (.branch false t34093 [(1,t34094),(3,t34095),(5,t34096),(7,t34097)])
theorem t15099_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,5,0,6,2] [] [] t15099 = true := by
  dsimp only [t15099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34093_ok,t34094_ok,t34095_ok,t34096_ok,t34097_ok]
  decide +kernel
def t15098 : CertTree := (.branch false t34088 [(1,t34089),(3,t34090),(5,t34091),(8,t34092)])
theorem t15098_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,5,6,0,2] [] [] t15098 = true := by
  dsimp only [t15098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34088_ok,t34089_ok,t34090_ok,t34091_ok,t34092_ok]
  decide +kernel
def t15097 : CertTree := (.branch false t34083 [(1,t34084),(3,t34085),(7,t34086),(8,t34087)])
theorem t15097_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,5,0,0,2] [] [] t15097 = true := by
  dsimp only [t15097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34083_ok,t34084_ok,t34085_ok,t34086_ok,t34087_ok]
  decide +kernel
def t15096 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(2,p 0x4a52)] [])
theorem t15096_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,5,0,0,2] [] [] t15096 = true := by
  decide +kernel
def t15095 : CertTree := (.advance 1 3 t34082)
theorem t15095_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,5,0,0,2] [] [] t15095 = true := by
  dsimp only [t15095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34082_ok]
  decide +kernel
def t15094 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t15094_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,5,0,0,2] [6] [] t15094 = true := by
  decide +kernel
def t5146 : CertTree := (.advance 2 4 t15113)
theorem t5146_ok : checkTreeNode 11 72 6 [3,0,1,5,0,4,0,0,0,2] [] [] t5146 = true := by
  dsimp only [t5146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15113_ok]
  decide +kernel
def t5145 : CertTree := (.advance 1 3 t15112)
theorem t5145_ok : checkTreeNode 11 72 6 [3,5,1,0,0,4,0,0,0,2] [] [] t5145 = true := by
  dsimp only [t5145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15112_ok]
  decide +kernel
def t5144 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t5144_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,0,0,2] [5] [] t5144 = true := by
  decide +kernel
def t5143 : CertTree := (.branch false t15106 [(1,t15107),(3,t15108),(5,t15109),(6,t15110),(7,t15111)])
theorem t5143_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,0,5,2] [] [] t5143 = true := by
  dsimp only [t5143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15106_ok,t15107_ok,t15108_ok,t15109_ok,t15110_ok,t15111_ok]
  decide +kernel
def t5142 : CertTree := (.branch false t15100 [(1,t15101),(3,t15102),(5,t15103),(6,t15104),(8,t15105)])
theorem t5142_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,5,0,2] [] [] t5142 = true := by
  dsimp only [t5142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15100_ok,t15101_ok,t15102_ok,t15103_ok,t15104_ok,t15105_ok]
  decide +kernel
def t5141 : CertTree := (.branch false t15094 [(1,t15095),(3,t15096),(5,t15097),(7,t15098),(8,t15099)])
theorem t5141_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,5,0,0,2] [] [] t5141 = true := by
  dsimp only [t5141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15094_ok,t15095_ok,t15096_ok,t15097_ok,t15098_ok,t15099_ok]
  decide +kernel
end Pure11L72
