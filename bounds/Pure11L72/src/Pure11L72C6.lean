import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230484 : CertTree := (.conflictDup 4 6 6 10)
theorem t230484_ok : checkTreeNode 11 72 19 [6,1,14,10,2,18,3,8,5,4] [] [] t230484 = true := by
  decide +kernel
def t230483 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t230483_ok : checkTreeNode 11 72 19 [6,1,14,10,2,0,3,8,5,4] [18] [] t230483 = true := by
  decide +kernel
def t230162 : CertTree := (.branch false t230483 [(5,t230484)])
theorem t230162_ok : checkTreeNode 11 72 18 [6,1,14,10,2,0,3,8,5,4] [] [] t230162 = true := by
  dsimp only [t230162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230483_ok,t230484_ok]
  decide +kernel
def t229448 : CertTree := (.advance 7 10 t230162)
theorem t229448_ok : checkTreeNode 11 72 17 [6,1,14,10,2,0,3,8,5,4] [] [] t229448 = true := by
  dsimp only [t229448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230162_ok]
  decide +kernel
def t227578 : CertTree := (.advance 6 9 t229448)
theorem t227578_ok : checkTreeNode 11 72 16 [6,1,14,10,2,0,3,8,5,4] [] [] t227578 = true := by
  dsimp only [t227578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229448_ok]
  decide +kernel
def t224101 : CertTree := (.conflictDup 5 7 7 10)
theorem t224101_ok : checkTreeNode 11 72 15 [6,1,0,10,2,14,3,8,5,4] [] [] t224101 = true := by
  decide +kernel
def t224100 : CertTree := (.advance 1 3 t227578)
theorem t224100_ok : checkTreeNode 11 72 15 [6,1,14,10,2,0,3,8,5,4] [] [] t224100 = true := by
  dsimp only [t224100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227578_ok]
  decide +kernel
def t224099 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224099_ok : checkTreeNode 11 72 15 [6,1,0,10,2,0,3,8,5,4] [14] [] t224099 = true := by
  decide +kernel
def t215860 : CertTree := (.branch false t224099 [(2,t224100),(5,t224101)])
theorem t215860_ok : checkTreeNode 11 72 14 [6,1,0,10,2,0,3,8,5,4] [] [] t215860 = true := by
  dsimp only [t215860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224099_ok,t224100_ok,t224101_ok]
  decide +kernel
def t215859 : CertTree := (.conflictDup 5 7 7 9)
theorem t215859_ok : checkTreeNode 11 72 14 [5,1,0,8,2,13,3,9,7,4] [] [] t215859 = true := by
  decide +kernel
def t215858 : CertTree := (.conflictDup 2 5 6 10)
theorem t215858_ok : checkTreeNode 11 72 14 [5,1,13,8,2,0,3,9,7,4] [] [] t215858 = true := by
  decide +kernel
def t215857 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215857_ok : checkTreeNode 11 72 14 [5,1,0,8,2,0,3,9,7,4] [13] [] t215857 = true := by
  decide +kernel
def t215856 : CertTree := (.conflictDup 4 6 7 9)
theorem t215856_ok : checkTreeNode 11 72 14 [5,1,0,9,2,13,3,7,8,4] [] [] t215856 = true := by
  decide +kernel
def t215855 : CertTree := (.conflictDup 0 3 7 10)
theorem t215855_ok : checkTreeNode 11 72 14 [5,1,13,9,2,0,3,7,8,4] [] [] t215855 = true := by
  decide +kernel
def t215854 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215854_ok : checkTreeNode 11 72 14 [5,1,0,9,2,0,3,7,8,4] [13] [] t215854 = true := by
  decide +kernel
def t199216 : CertTree := (.advance 7 9 t215860)
theorem t199216_ok : checkTreeNode 11 72 13 [6,1,0,10,2,0,3,8,5,4] [] [] t199216 = true := by
  dsimp only [t199216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215860_ok]
  decide +kernel
def t199215 : CertTree := (.conflictDup 4 6 6 8)
theorem t199215_ok : checkTreeNode 11 72 13 [6,1,0,8,2,12,3,11,5,4] [] [] t199215 = true := by
  decide +kernel
def t199214 : CertTree := (.conflictDup 2 4 7 10)
theorem t199214_ok : checkTreeNode 11 72 13 [6,1,12,8,2,0,3,11,5,4] [] [] t199214 = true := by
  decide +kernel
def t199213 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199213_ok : checkTreeNode 11 72 13 [6,1,0,8,2,0,3,11,5,4] [12] [] t199213 = true := by
  decide +kernel
def t199212 : CertTree := (.conflictDup 3 6 7 10)
theorem t199212_ok : checkTreeNode 11 72 13 [6,1,0,8,2,11,3,12,5,4] [] [] t199212 = true := by
  decide +kernel
def t199211 : CertTree := (.conflictDup 1 3 4 6)
theorem t199211_ok : checkTreeNode 11 72 13 [6,1,12,8,2,11,3,0,5,4] [] [] t199211 = true := by
  decide +kernel
def t199210 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199210_ok : checkTreeNode 11 72 13 [6,1,0,8,2,11,3,0,5,4] [12] [] t199210 = true := by
  decide +kernel
def t199209 : CertTree := (.branch false t215857 [(2,t215858),(5,t215859)])
theorem t199209_ok : checkTreeNode 11 72 13 [5,1,0,8,2,0,3,9,7,4] [] [] t199209 = true := by
  dsimp only [t199209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215857_ok,t215858_ok,t215859_ok]
  decide +kernel
def t199208 : CertTree := (.conflictDup 4 7 7 9)
theorem t199208_ok : checkTreeNode 11 72 13 [5,1,8,0,2,12,3,10,7,4] [] [] t199208 = true := by
  decide +kernel
def t199207 : CertTree := (.conflictDup 1 4 7 10)
theorem t199207_ok : checkTreeNode 11 72 13 [5,1,8,12,2,0,3,10,7,4] [] [] t199207 = true := by
  decide +kernel
def t199206 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199206_ok : checkTreeNode 11 72 13 [5,1,8,0,2,0,3,10,7,4] [12] [] t199206 = true := by
  decide +kernel
def t199205 : CertTree := (.branch false t215854 [(2,t215855),(5,t215856)])
theorem t199205_ok : checkTreeNode 11 72 13 [5,1,0,9,2,0,3,7,8,4] [] [] t199205 = true := by
  dsimp only [t199205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215854_ok,t215855_ok,t215856_ok]
  decide +kernel
def t171951 : CertTree := (.advance 3 5 t199216)
theorem t171951_ok : checkTreeNode 11 72 12 [6,1,0,10,2,0,3,8,5,4] [] [] t171951 = true := by
  dsimp only [t171951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199216_ok]
  decide +kernel
def t171950 : CertTree := (.branch false t199213 [(2,t199214),(5,t199215)])
theorem t171950_ok : checkTreeNode 11 72 12 [6,1,0,8,2,0,3,11,5,4] [] [] t171950 = true := by
  dsimp only [t171950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199213_ok,t199214_ok,t199215_ok]
  decide +kernel
def t171949 : CertTree := (.branch false t199210 [(2,t199211),(7,t199212)])
theorem t171949_ok : checkTreeNode 11 72 12 [6,1,0,8,2,11,3,0,5,4] [] [] t171949 = true := by
  dsimp only [t171949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199210_ok,t199211_ok,t199212_ok]
  decide +kernel
def t171948 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t171948_ok : checkTreeNode 11 72 12 [6,1,11,8,2,0,3,0,5,4] [] [] t171948 = true := by
  decide +kernel
def t171947 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t171947_ok : checkTreeNode 11 72 12 [6,1,0,8,2,0,3,0,5,4] [11] [] t171947 = true := by
  decide +kernel
def t171946 : CertTree := (.advance 6 8 t199209)
theorem t171946_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,3,9,7,4] [] [] t171946 = true := by
  dsimp only [t171946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199209_ok]
  decide +kernel
def t171945 : CertTree := (.branch false t199206 [(3,t199207),(5,t199208)])
theorem t171945_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,3,10,7,4] [] [] t171945 = true := by
  dsimp only [t171945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199206_ok,t199207_ok,t199208_ok]
  decide +kernel
def t171944 : CertTree := (.advance 8 10 t199205)
theorem t171944_ok : checkTreeNode 11 72 12 [5,1,0,9,2,0,3,7,8,4] [] [] t171944 = true := by
  dsimp only [t171944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199205_ok]
  decide +kernel
def t171943 : CertTree := (.conflictDup 5 7 8 10)
theorem t171943_ok : checkTreeNode 11 72 12 [5,1,7,0,2,11,3,9,10,4] [] [] t171943 = true := by
  decide +kernel
def t171942 : CertTree := (.conflictDup 1 4 7 9)
theorem t171942_ok : checkTreeNode 11 72 12 [5,1,7,11,2,0,3,9,10,4] [] [] t171942 = true := by
  decide +kernel
def t171941 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171941_ok : checkTreeNode 11 72 12 [5,1,7,0,2,0,3,9,10,4] [11] [] t171941 = true := by
  decide +kernel
def t136654 : CertTree := (.conflictDup 5 7 7 9)
theorem t136654_ok : checkTreeNode 11 72 11 [6,1,0,0,2,10,3,8,5,4] [] [] t136654 = true := by
  decide +kernel
def t136653 : CertTree := (.advance 6 8 t171951)
theorem t136653_ok : checkTreeNode 11 72 11 [6,1,0,10,2,0,3,8,5,4] [] [] t136653 = true := by
  dsimp only [t136653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171951_ok]
  decide +kernel
def t136652 : CertTree := (.conflictDup 0 3 7 10)
theorem t136652_ok : checkTreeNode 11 72 11 [6,1,10,0,2,0,3,8,5,4] [] [] t136652 = true := by
  decide +kernel
def t136651 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136651_ok : checkTreeNode 11 72 11 [6,1,0,0,2,0,3,8,5,4] [10] [] t136651 = true := by
  decide +kernel
def t136650 : CertTree := (.branch false t171947 [(2,t171948),(5,t171949),(7,t171950)])
theorem t136650_ok : checkTreeNode 11 72 11 [6,1,0,8,2,0,3,0,5,4] [] [] t136650 = true := by
  dsimp only [t136650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171947_ok,t171948_ok,t171949_ok,t171950_ok]
  decide +kernel
def t136649 : CertTree := (.advance 8 10 t171946)
theorem t136649_ok : checkTreeNode 11 72 11 [5,1,0,8,2,0,3,9,7,4] [] [] t136649 = true := by
  dsimp only [t136649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171946_ok]
  decide +kernel
def t136648 : CertTree := (.advance 8 10 t171945)
theorem t136648_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,3,10,7,4] [] [] t136648 = true := by
  dsimp only [t136648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171945_ok]
  decide +kernel
def t136647 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t136647_ok : checkTreeNode 11 72 11 [5,1,8,0,2,10,3,0,7,4] [] [] t136647 = true := by
  decide +kernel
def t136646 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t136646_ok : checkTreeNode 11 72 11 [5,1,8,10,2,0,3,0,7,4] [] [] t136646 = true := by
  decide +kernel
def t136645 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136645_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,3,0,7,4] [10] [] t136645 = true := by
  decide +kernel
def t136644 : CertTree := (.advance 3 5 t171944)
theorem t136644_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,3,7,8,4] [] [] t136644 = true := by
  dsimp only [t136644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171944_ok]
  decide +kernel
def t136643 : CertTree := (.branch false t171941 [(3,t171942),(5,t171943)])
theorem t136643_ok : checkTreeNode 11 72 11 [5,1,7,0,2,0,3,9,10,4] [] [] t136643 = true := by
  dsimp only [t136643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171941_ok,t171942_ok,t171943_ok]
  decide +kernel
def t136642 : CertTree := (.conflictDup 4 6 6 8)
theorem t136642_ok : checkTreeNode 11 72 11 [5,1,7,0,2,10,3,9,0,4] [] [] t136642 = true := by
  decide +kernel
def t136641 : CertTree := (.conflictDup 3 5 6 8)
theorem t136641_ok : checkTreeNode 11 72 11 [5,1,7,10,2,0,3,9,0,4] [] [] t136641 = true := by
  decide +kernel
def t136640 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136640_ok : checkTreeNode 11 72 11 [5,1,7,0,2,0,3,9,0,4] [10] [] t136640 = true := by
  decide +kernel
def t97784 : CertTree := (.branch false t136651 [(2,t136652),(3,t136653),(5,t136654)])
theorem t97784_ok : checkTreeNode 11 72 10 [6,1,0,0,2,0,3,8,5,4] [] [] t97784 = true := by
  dsimp only [t97784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136651_ok,t136652_ok,t136653_ok,t136654_ok]
  decide +kernel
def t97783 : CertTree := (.advance 3 5 t136650)
theorem t97783_ok : checkTreeNode 11 72 10 [6,1,0,8,2,0,3,0,5,4] [] [] t97783 = true := by
  dsimp only [t97783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136650_ok]
  decide +kernel
def t97782 : CertTree := (.advance 3 5 t136649)
theorem t97782_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,3,9,7,4] [] [] t97782 = true := by
  dsimp only [t97782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136649_ok]
  decide +kernel
def t97781 : CertTree := (.conflictDup 4 6 8 10)
theorem t97781_ok : checkTreeNode 11 72 10 [5,1,0,8,2,9,3,0,7,4] [] [] t97781 = true := by
  decide +kernel
def t97780 : CertTree := (.conflictDup 1 3 3 5)
theorem t97780_ok : checkTreeNode 11 72 10 [5,1,9,8,2,0,3,0,7,4] [] [] t97780 = true := by
  decide +kernel
def t97779 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97779_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,3,0,7,4] [9] [] t97779 = true := by
  decide +kernel
def t97778 : CertTree := (.branch false t136645 [(3,t136646),(5,t136647),(7,t136648)])
theorem t97778_ok : checkTreeNode 11 72 10 [5,1,8,0,2,0,3,0,7,4] [] [] t97778 = true := by
  dsimp only [t97778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136645_ok,t136646_ok,t136647_ok,t136648_ok]
  decide +kernel
def t97777 : CertTree := (.conflictDup 5 7 8 10)
theorem t97777_ok : checkTreeNode 11 72 10 [5,1,0,0,2,9,3,7,8,4] [] [] t97777 = true := by
  decide +kernel
def t97776 : CertTree := (.advance 6 8 t136644)
theorem t97776_ok : checkTreeNode 11 72 10 [5,1,0,9,2,0,3,7,8,4] [] [] t97776 = true := by
  dsimp only [t97776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136644_ok]
  decide +kernel
def t97775 : CertTree := (.conflictDup 0 3 7 9)
theorem t97775_ok : checkTreeNode 11 72 10 [5,1,9,0,2,0,3,7,8,4] [] [] t97775 = true := by
  decide +kernel
def t97774 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97774_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,3,7,8,4] [9] [] t97774 = true := by
  decide +kernel
def t97773 : CertTree := (.conflictDup 0 3 8 10)
theorem t97773_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,3,0,9,4] [] [] t97773 = true := by
  decide +kernel
def t97772 : CertTree := (.branch false t136640 [(3,t136641),(5,t136642),(8,t136643)])
theorem t97772_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,3,9,0,4] [] [] t97772 = true := by
  dsimp only [t97772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136640_ok,t136641_ok,t136642_ok,t136643_ok]
  decide +kernel
def t97771 : CertTree := (.dual 9996 [(571,p 0x555290714830a41488e41872083102),(858,p 0x1544841c2108),(428,p 0xaa2420e),(857,p 0x5252)] [])
theorem t97771_ok : checkTreeNode 11 72 10 [5,1,7,0,2,9,3,0,0,4] [] [] t97771 = true := by
  decide +kernel
def t97770 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t97770_ok : checkTreeNode 11 72 10 [5,1,7,9,2,0,3,0,0,4] [] [] t97770 = true := by
  decide +kernel
def t97769 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97769_ok : checkTreeNode 11 72 10 [5,1,7,0,2,0,3,0,0,4] [9] [] t97769 = true := by
  decide +kernel
def t97768 : CertTree := (.conflictDup 4 6 6 8)
theorem t97768_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,3,8,7,6] [] [] t97768 = true := by
  decide +kernel
def t97767 : CertTree := (.conflictDup 3 5 6 8)
theorem t97767_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,3,8,7,6] [] [] t97767 = true := by
  decide +kernel
def t97766 : CertTree := (.dual 16 [(2,p 0x44831458a41852082102),(1,p 0x3c73142908)] [])
theorem t97766_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,3,8,7,6] [] [] t97766 = true := by
  decide +kernel
def t97765 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97765_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,3,8,7,6] [9] [] t97765 = true := by
  decide +kernel
def t97764 : CertTree := (.conflictDup 4 7 8 10)
theorem t97764_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,3,7,8,6] [] [] t97764 = true := by
  decide +kernel
def t97763 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t97763_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,3,7,8,6] [] [] t97763 = true := by
  decide +kernel
def t97762 : CertTree := (.conflictDup 0 3 8 10)
theorem t97762_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,3,7,8,6] [] [] t97762 = true := by
  decide +kernel
def t97761 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97761_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,3,7,8,6] [9] [] t97761 = true := by
  decide +kernel
def t59956 : CertTree := (.advance 8 10 t97784)
theorem t59956_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,3,8,5,4] [] [] t59956 = true := by
  dsimp only [t59956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97784_ok]
  decide +kernel
def t59955 : CertTree := (.dual 2 [(1,p 0x44841c58e18c4)] [])
theorem t59955_ok : checkTreeNode 11 72 9 [6,1,0,0,2,8,3,0,5,4] [] [] t59955 = true := by
  decide +kernel
def t59954 : CertTree := (.advance 8 10 t97783)
theorem t59954_ok : checkTreeNode 11 72 9 [6,1,0,8,2,0,3,0,5,4] [] [] t59954 = true := by
  dsimp only [t59954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97783_ok]
  decide +kernel
def t59953 : CertTree := (.conflictDup 1 3 8 10)
theorem t59953_ok : checkTreeNode 11 72 9 [6,1,8,0,2,0,3,0,5,4] [] [] t59953 = true := by
  decide +kernel
def t59952 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59952_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,3,0,5,4] [8] [] t59952 = true := by
  decide +kernel
def t59951 : CertTree := (.conflictDup 6 8 8 10)
theorem t59951_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,3,8,7,4] [] [] t59951 = true := by
  decide +kernel
def t59950 : CertTree := (.conflictDup 5 7 8 10)
theorem t59950_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,3,0,7,4] [] [] t59950 = true := by
  decide +kernel
def t59949 : CertTree := (.branch false t97779 [(2,t97780),(5,t97781),(7,t97782)])
theorem t59949_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,3,0,7,4] [] [] t59949 = true := by
  dsimp only [t59949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97779_ok,t97780_ok,t97781_ok,t97782_ok]
  decide +kernel
def t59948 : CertTree := (.advance 1 3 t97778)
theorem t59948_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,3,0,7,4] [] [] t59948 = true := by
  dsimp only [t59948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97778_ok]
  decide +kernel
def t59947 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59947_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,3,0,7,4] [8] [] t59947 = true := by
  decide +kernel
def t59946 : CertTree := (.branch false t97774 [(2,t97775),(3,t97776),(5,t97777)])
theorem t59946_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,3,7,8,4] [] [] t59946 = true := by
  dsimp only [t59946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97774_ok,t97775_ok,t97776_ok,t97777_ok]
  decide +kernel
def t59945 : CertTree := (.conflictDup 4 6 6 8)
theorem t59945_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,3,7,0,4] [] [] t59945 = true := by
  decide +kernel
def t59944 : CertTree := (.conflictDup 3 5 6 8)
theorem t59944_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,3,7,0,4] [] [] t59944 = true := by
  decide +kernel
def t59943 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t59943_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,3,7,0,4] [] [] t59943 = true := by
  decide +kernel
def t59942 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59942_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,3,7,0,4] [8] [] t59942 = true := by
  decide +kernel
def t59941 : CertTree := (.branch false t97769 [(3,t97770),(5,t97771),(7,t97772),(8,t97773)])
theorem t59941_ok : checkTreeNode 11 72 9 [5,1,7,0,2,0,3,0,0,4] [] [] t59941 = true := by
  dsimp only [t59941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97769_ok,t97770_ok,t97771_ok,t97772_ok,t97773_ok]
  decide +kernel
def t59940 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t59940_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,3,8,4,5] [] [] t59940 = true := by
  decide +kernel
def t59939 : CertTree := (.dual 10002 [(222,p 0x2a520e290614828f3c718830c2),(445,p 0x2a520e290614828f34618828c2),(666,p 0x990838b1c318818c2)] [])
theorem t59939_ok : checkTreeNode 11 72 9 [6,1,0,0,2,8,3,0,4,5] [] [] t59939 = true := by
  decide +kernel
def t59938 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t59938_ok : checkTreeNode 11 72 9 [6,1,0,8,2,0,3,0,4,5] [] [] t59938 = true := by
  decide +kernel
def t59937 : CertTree := (.conflictDup 1 3 8 10)
theorem t59937_ok : checkTreeNode 11 72 9 [6,1,8,0,2,0,3,0,4,5] [] [] t59937 = true := by
  decide +kernel
def t59936 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59936_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,3,0,4,5] [8] [] t59936 = true := by
  decide +kernel
def t59935 : CertTree := (.branch false t97765 [(2,t97766),(3,t97767),(5,t97768)])
theorem t59935_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,3,8,7,6] [] [] t59935 = true := by
  dsimp only [t59935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97765_ok,t97766_ok,t97767_ok,t97768_ok]
  decide +kernel
def t59934 : CertTree := (.conflictDup 4 7 8 10)
theorem t59934_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,3,0,7,6] [] [] t59934 = true := by
  decide +kernel
def t59933 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t59933_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,3,0,7,6] [] [] t59933 = true := by
  decide +kernel
def t59932 : CertTree := (.conflictDup 0 3 8 10)
theorem t59932_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,3,0,7,6] [] [] t59932 = true := by
  decide +kernel
def t59931 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59931_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,3,0,7,6] [8] [] t59931 = true := by
  decide +kernel
def t59930 : CertTree := (.branch false t97761 [(2,t97762),(3,t97763),(5,t97764)])
theorem t59930_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,3,7,8,6] [] [] t59930 = true := by
  dsimp only [t59930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97761_ok,t97762_ok,t97763_ok,t97764_ok]
  decide +kernel
def t59929 : CertTree := (.conflictDup 4 6 6 8)
theorem t59929_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,3,7,0,6] [] [] t59929 = true := by
  decide +kernel
def t59928 : CertTree := (.conflictDup 3 5 6 8)
theorem t59928_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,3,7,0,6] [] [] t59928 = true := by
  decide +kernel
def t59927 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(2,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t59927_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,3,7,0,6] [] [] t59927 = true := by
  decide +kernel
def t59926 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59926_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,3,7,0,6] [8] [] t59926 = true := by
  decide +kernel
def t59925 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t59925_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,3,8,6,7] [] [] t59925 = true := by
  decide +kernel
def t59924 : CertTree := (.conflictDup 4 7 8 10)
theorem t59924_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,3,0,6,7] [] [] t59924 = true := by
  decide +kernel
def t59923 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t59923_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,3,0,6,7] [] [] t59923 = true := by
  decide +kernel
def t59922 : CertTree := (.conflictDup 0 3 8 10)
theorem t59922_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,3,0,6,7] [] [] t59922 = true := by
  decide +kernel
def t59921 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59921_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,3,0,6,7] [8] [] t59921 = true := by
  decide +kernel
def t30509 : CertTree := (.branch false t59952 [(2,t59953),(3,t59954),(5,t59955),(7,t59956)])
theorem t30509_ok : checkTreeNode 11 72 8 [6,1,0,0,2,0,3,0,5,4] [] [] t30509 = true := by
  dsimp only [t30509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59952_ok,t59953_ok,t59954_ok,t59955_ok,t59956_ok]
  decide +kernel
def t30508 : CertTree := (.branch false t59947 [(2,t59948),(3,t59949),(5,t59950),(7,t59951)])
theorem t30508_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,3,0,7,4] [] [] t30508 = true := by
  dsimp only [t30508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59947_ok,t59948_ok,t59949_ok,t59950_ok,t59951_ok]
  decide +kernel
def t30507 : CertTree := (.branch false t59942 [(2,t59943),(3,t59944),(5,t59945),(8,t59946)])
theorem t30507_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,3,7,0,4] [] [] t30507 = true := by
  dsimp only [t30507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59942_ok,t59943_ok,t59944_ok,t59945_ok,t59946_ok]
  decide +kernel
def t30506 : CertTree := (.dual 2 [(1,p 0x1544841c58e18c4)] [])
theorem t30506_ok : checkTreeNode 11 72 8 [5,1,0,0,2,7,3,0,0,4] [] [] t30506 = true := by
  decide +kernel
def t30505 : CertTree := (.dual 9999 [(370,p 0xaaa520e4c931441882c518828c2),(741,p 0xaaa520e44831439882c518828c2)] [])
theorem t30505_ok : checkTreeNode 11 72 8 [5,1,0,7,2,0,3,0,0,4] [] [] t30505 = true := by
  decide +kernel
def t30504 : CertTree := (.advance 1 3 t59941)
theorem t30504_ok : checkTreeNode 11 72 8 [5,1,7,0,2,0,3,0,0,4] [] [] t30504 = true := by
  dsimp only [t30504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59941_ok]
  decide +kernel
def t30503 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30503_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,3,0,0,4] [7] [] t30503 = true := by
  decide +kernel
def t30502 : CertTree := (.branch false t59936 [(2,t59937),(3,t59938),(5,t59939),(7,t59940)])
theorem t30502_ok : checkTreeNode 11 72 8 [6,1,0,0,2,0,3,0,4,5] [] [] t30502 = true := by
  dsimp only [t30502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59936_ok,t59937_ok,t59938_ok,t59939_ok,t59940_ok]
  decide +kernel
def t30501 : CertTree := (.branch false t59931 [(2,t59932),(3,t59933),(5,t59934),(7,t59935)])
theorem t30501_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,3,0,7,6] [] [] t30501 = true := by
  dsimp only [t30501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59931_ok,t59932_ok,t59933_ok,t59934_ok,t59935_ok]
  decide +kernel
def t30500 : CertTree := (.branch false t59926 [(2,t59927),(3,t59928),(5,t59929),(8,t59930)])
theorem t30500_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,3,7,0,6] [] [] t30500 = true := by
  dsimp only [t30500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59926_ok,t59927_ok,t59928_ok,t59929_ok,t59930_ok]
  decide +kernel
def t30499 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c518828c2),(2,p 0x2a990838b1c318818c2),(1,p 0x1521081218c6),(1,p 0x5484202108)] [])
theorem t30499_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,3,0,0,6] [] [] t30499 = true := by
  decide +kernel
def t30498 : CertTree := (.dual 9999 [(370,p 0xaaa520e4c931441882c518828c2),(741,p 0xaaa520e44831439882c518828c2)] [])
theorem t30498_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,3,0,0,6] [] [] t30498 = true := by
  decide +kernel
def t30497 : CertTree := (.dual 10000 [(833,p 0xaaa520e44831478a41852082902),(834,p 0xaa6420e3c73142908),(833,p 0x264210),(1667,p 0x4a52)] [])
theorem t30497_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,3,0,0,6] [] [] t30497 = true := by
  decide +kernel
def t30496 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30496_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,3,0,0,6] [7] [] t30496 = true := by
  decide +kernel
def t30495 : CertTree := (.branch false t59921 [(2,t59922),(3,t59923),(5,t59924),(7,t59925)])
theorem t30495_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,3,0,6,7] [] [] t30495 = true := by
  dsimp only [t30495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59921_ok,t59922_ok,t59923_ok,t59924_ok,t59925_ok]
  decide +kernel
def t30494 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t30494_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,3,7,6,0] [] [] t30494 = true := by
  decide +kernel
def t30493 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30493_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,3,0,6,0] [] [] t30493 = true := by
  decide +kernel
def t30492 : CertTree := (.dual 10003 [(526,p 0x1529492a520e548314398834518828c2),(527,p 0x1529492a520e44831439882c518828c2),(526,p 0xa5284210)] [])
theorem t30492_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,3,0,6,0] [] [] t30492 = true := by
  decide +kernel
def t30491 : CertTree := (.dual 10000 [(909,p 0x1529492a520e44831468a41852082902),(909,p 0x15294926420e3c73142908),(4546,p 0x5294)] [])
theorem t30491_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,3,0,6,0] [] [] t30491 = true := by
  decide +kernel
def t30490 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t30490_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,3,0,6,0] [7] [] t30490 = true := by
  decide +kernel
def t12629 : CertTree := (.conflictDup 6 8 8 10)
theorem t12629_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,3,6,5,4] [] [] t12629 = true := by
  decide +kernel
def t12628 : CertTree := (.conflictDup 5 7 8 10)
theorem t12628_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,3,0,5,4] [] [] t12628 = true := by
  decide +kernel
def t12627 : CertTree := (.dual 9 [(1,p 0x54a41c890628731058a310b),(1,p 0x21080c6305),(1,p 0x5)] [])
theorem t12627_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,3,0,5,4] [] [] t12627 = true := by
  decide +kernel
def t12626 : CertTree := (.dual 10004 [(278,p 0x54a41ca94628f1c830e410b),(833,p 0x54a41c78e628b14830a4107),(556,p 0x990838f1cc50a4207),(2222,p 0x5)] [])
theorem t12626_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,3,0,5,4] [] [] t12626 = true := by
  decide +kernel
def t12625 : CertTree := (.advance 0 2 t30509)
theorem t12625_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,3,0,5,4] [] [] t12625 = true := by
  dsimp only [t12625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30509_ok]
  decide +kernel
def t12624 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12624_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,3,0,5,4] [6] [] t12624 = true := by
  decide +kernel
def t12623 : CertTree := (.branch false t30503 [(2,t30504),(3,t30505),(5,t30506),(7,t30507),(8,t30508)])
theorem t12623_ok : checkTreeNode 11 72 7 [5,1,0,0,2,0,3,0,0,4] [] [] t12623 = true := by
  dsimp only [t12623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30503_ok,t30504_ok,t30505_ok,t30506_ok,t30507_ok,t30508_ok]
  decide +kernel
def t12622 : CertTree := (.conflictDup 6 8 8 10)
theorem t12622_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,3,6,4,5] [] [] t12622 = true := by
  decide +kernel
def t12621 : CertTree := (.conflictDup 5 7 8 10)
theorem t12621_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,3,0,4,5] [] [] t12621 = true := by
  decide +kernel
def t12620 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t12620_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,3,0,4,5] [] [] t12620 = true := by
  decide +kernel
def t12619 : CertTree := (.dual 10004 [(278,p 0x54a41ca94628f1c830e410b),(833,p 0x54a41c78e628b14830a4107),(556,p 0x990838f1cc50a4207),(2222,p 0x5)] [])
theorem t12619_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,3,0,4,5] [] [] t12619 = true := by
  decide +kernel
def t12618 : CertTree := (.advance 0 2 t30502)
theorem t12618_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,3,0,4,5] [] [] t12618 = true := by
  dsimp only [t12618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30502_ok]
  decide +kernel
def t12617 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12617_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,3,0,4,5] [6] [] t12617 = true := by
  decide +kernel
def t12616 : CertTree := (.branch false t30496 [(2,t30497),(3,t30498),(5,t30499),(7,t30500),(8,t30501)])
theorem t12616_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,3,0,0,6] [] [] t12616 = true := by
  dsimp only [t12616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30496_ok,t30497_ok,t30498_ok,t30499_ok,t30500_ok,t30501_ok]
  decide +kernel
def t12615 : CertTree := (.branch false t30490 [(2,t30491),(3,t30492),(5,t30493),(7,t30494),(9,t30495)])
theorem t12615_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,3,0,6,0] [] [] t12615 = true := by
  dsimp only [t12615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30490_ok,t30491_ok,t30492_ok,t30493_ok,t30494_ok,t30495_ok]
  decide +kernel
def t12614 : CertTree := (.dual 25 [(1,p 0x2aa94940a49c992628f2c518828c2),(1,p 0x2aa94940a49c990628d2c518828c2),(1,p 0x2aa94940a49c990628b2c418820c2),(3,p 0x2a4a52),(10,p 0x5294)] [])
theorem t12614_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,3,6,0,0] [] [] t12614 = true := by
  decide +kernel
def t12613 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t12613_ok : checkTreeNode 11 72 7 [4,1,0,0,2,6,3,0,0,0] [] [] t12613 = true := by
  decide +kernel
def t12612 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12612_ok : checkTreeNode 11 72 7 [4,1,0,6,2,0,3,0,0,0] [] [] t12612 = true := by
  decide +kernel
def t12611 : CertTree := (.dual 10000 [(1111,p 0x2aaaa4a0e44831468a41852082902),(1111,p 0x55321081a318a),(1111,p 0xaa64210),(1111,p 0x2a4a52),(3334,p 0x5294)] [])
theorem t12611_ok : checkTreeNode 11 72 7 [4,1,6,0,2,0,3,0,0,0] [] [] t12611 = true := by
  decide +kernel
def t12610 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t12610_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,3,0,0,0] [6] [] t12610 = true := by
  decide +kernel
def t3969 : CertTree := (.branch false t12624 [(0,t12625),(2,t12626),(3,t12627),(5,t12628),(7,t12629)])
theorem t3969_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,3,0,5,4] [] [] t3969 = true := by
  dsimp only [t3969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12624_ok,t12625_ok,t12626_ok,t12627_ok,t12628_ok,t12629_ok]
  decide +kernel
def t3968 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a58a3107),(295,p 0x15292814939120c5165863107),(294,p 0x54a4a05863185),(1176,p 0x3)] [])
theorem t3968_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,3,5,0,4] [] [] t3968 = true := by
  decide +kernel
def t3967 : CertTree := (.dual 10006 [(313,p 0x1554a41c520c29051e78a310b),(312,p 0x1554a41c520c21051e68a310b),(313,p 0x1554a41c520c21051e68a3107),(937,p 0x2929063183),(5000,p 0x3)] [])
theorem t3967_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,3,0,0,4] [] [] t3967 = true := by
  decide +kernel
def t3966 : CertTree := (.dual 10000 [(1111,p 0x1554a41c890628831058a310b),(1111,p 0x149483),(3334,p 0x3)] [])
theorem t3966_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,3,0,0,4] [] [] t3966 = true := by
  decide +kernel
def t3965 : CertTree := (.dual 9999 [(106,p 0x1554a41ca92628f1c830e410b),(426,p 0x1554a41c890628f14830a410b),(585,p 0x1554a41c890628b14830a4107),(372,p 0x2a890838f1cc50a4207),(2234,p 0x129485)] [])
theorem t3965_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,3,0,0,4] [] [] t3965 = true := by
  decide +kernel
def t3964 : CertTree := (.advance 0 2 t12623)
theorem t3964_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,3,0,0,4] [] [] t3964 = true := by
  dsimp only [t3964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12623_ok]
  decide +kernel
def t3963 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t3963_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,3,0,0,4] [5] [] t3963 = true := by
  decide +kernel
def t3962 : CertTree := (.branch false t12617 [(0,t12618),(2,t12619),(3,t12620),(5,t12621),(7,t12622)])
theorem t3962_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,3,0,4,5] [] [] t3962 = true := by
  dsimp only [t3962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12617_ok,t12618_ok,t12619_ok,t12620_ok,t12621_ok,t12622_ok]
  decide +kernel
def t3961 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t3961_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,3,5,4,0] [] [] t3961 = true := by
  decide +kernel
def t3960 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t3960_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,3,0,4,0] [] [] t3960 = true := by
  decide +kernel
def t3959 : CertTree := (.dual 8 [(1,p 0x2a529254a41c98e628731058a3109),(2,p 0xa94a485)] [])
theorem t3959_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,3,0,4,0] [] [] t3959 = true := by
  decide +kernel
def t3958 : CertTree := (.dual 10000 [(769,p 0x2a529254a41c992628f18830a410b),(385,p 0x1529492a520e3c731458a4187),(5000,p 0x14a503)] [])
theorem t3958_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,3,0,4,0] [] [] t3958 = true := by
  decide +kernel
def t3957 : CertTree := (.dual 10001 [(909,p 0x2a529254a41c990628f2c518828c2),(455,p 0x2a52924c941c78e628b1c318818c2),(227,p 0x294a0e18c4),(5227,p 0x5294)] [])
theorem t3957_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,3,0,4,0] [] [] t3957 = true := by
  decide +kernel
def t3956 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t3956_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,3,0,4,0] [5] [] t3956 = true := by
  decide +kernel
def t3955 : CertTree := (.branch false t12610 [(2,t12611),(3,t12612),(5,t12613),(7,t12614),(8,t12615),(9,t12616)])
theorem t3955_ok : checkTreeNode 11 72 6 [4,1,0,0,2,0,3,0,0,0] [] [] t3955 = true := by
  dsimp only [t3955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12610_ok,t12611_ok,t12612_ok,t12613_ok,t12614_ok,t12615_ok,t12616_ok]
  decide +kernel
def t905 : CertTree := (.branch false t3963 [(0,t3964),(2,t3965),(3,t3966),(5,t3967),(7,t3968),(8,t3969)])
theorem t905_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,3,0,0,4] [] [] t905 = true := by
  dsimp only [t905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3963_ok,t3964_ok,t3965_ok,t3966_ok,t3967_ok,t3968_ok,t3969_ok]
  decide +kernel
def t904 : CertTree := (.branch false t3956 [(0,t3957),(2,t3958),(3,t3959),(5,t3960),(7,t3961),(9,t3962)])
theorem t904_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,3,0,4,0] [] [] t904 = true := by
  dsimp only [t904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3956_ok,t3957_ok,t3958_ok,t3959_ok,t3960_ok,t3961_ok,t3962_ok]
  decide +kernel
def t903 : CertTree := (.dual 10000 [(256,p 0x555292814939324c51e58a3109),(1026,p 0x55529281493911cc51a5883109),(256,p 0x55529281493911cc5163863107),(257,p 0xa929485),(3590,p 0x14a503)] [])
theorem t903_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,3,4,0,0] [] [] t903 = true := by
  decide +kernel
def t902 : CertTree := (.dual 9999 [(571,p 0x55554a41c520c29051e68c310d),(858,p 0x55529081a3863107),(285,p 0x155484203863105),(286,p 0x2a9908405),(2857,p 0x14a503)] [])
theorem t902_ok : checkTreeNode 11 72 5 [0,1,0,0,2,4,3,0,0,0] [] [] t902 = true := by
  decide +kernel
def t901 : CertTree := (.dual 9999 [(667,p 0x55554a41c98e628731058a3109),(666,p 0x55554a41c88e62873105883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t901_ok : checkTreeNode 11 72 5 [0,1,0,4,2,0,3,0,0,0] [] [] t901 = true := by
  decide +kernel
def t900 : CertTree := (.dual 10001 [(667,p 0x55554a41c890628d14830a410b),(666,p 0x55554941c78e628b14830a4107),(1334,p 0x1554842068c6287),(666,p 0x14a503)] [])
theorem t900_ok : checkTreeNode 11 72 5 [0,1,4,0,2,0,3,0,0,0] [] [] t900 = true := by
  decide +kernel
def t899 : CertTree := (.advance 0 2 t3955)
theorem t899_ok : checkTreeNode 11 72 5 [4,1,0,0,2,0,3,0,0,0] [] [] t899 = true := by
  dsimp only [t899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3955_ok]
  decide +kernel
def t898 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e68a310b),(2,p 0xaaaa9483911cc51a5883109),(2,p 0x2aa94840f18c5163863107),(1,p 0x2a525218c6084205),(9,p 0x14a503)] [])
theorem t898_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,3,0,0,0] [4] [] t898 = true := by
  decide +kernel
def t145 : CertTree := (.branch false t898 [(0,t899),(2,t900),(3,t901),(5,t902),(7,t903),(8,t904),(9,t905)])
theorem t145_ok : checkTreeNode 11 72 4 [0,1,0,0,2,0,3,0,0,0] [] [] t145 = true := by
  dsimp only [t145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t898_ok,t899_ok,t900_ok,t901_ok,t902_ok,t903_ok,t904_ok,t905_ok]
  decide +kernel
end Pure11L72
