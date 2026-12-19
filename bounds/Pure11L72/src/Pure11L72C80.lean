import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220710 : CertTree := (.conflictDup 1 3 6 10)
theorem t220710_ok : checkTreeNode 11 72 15 [1,10,14,2,4,13,9,7,5,3] [] [] t220710 = true := by
  decide +kernel
def t220709 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220709_ok : checkTreeNode 11 72 15 [1,10,0,2,4,13,9,7,5,3] [14] [] t220709 = true := by
  decide +kernel
def t220708 : CertTree := (.conflictDup 0 4 6 10)
theorem t220708_ok : checkTreeNode 11 72 15 [1,9,14,2,4,13,11,7,5,3] [] [] t220708 = true := by
  decide +kernel
def t220707 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t220707_ok : checkTreeNode 11 72 15 [1,9,0,2,4,13,11,7,5,3] [14] [] t220707 = true := by
  decide +kernel
def t220706 : CertTree := (.conflictDup 0 3 6 9)
theorem t220706_ok : checkTreeNode 11 72 15 [1,8,14,2,4,13,11,5,7,3] [] [] t220706 = true := by
  decide +kernel
def t220705 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220705_ok : checkTreeNode 11 72 15 [1,8,0,2,4,13,11,5,7,3] [14] [] t220705 = true := by
  decide +kernel
def t220704 : CertTree := (.conflictDup 3 6 6 9)
theorem t220704_ok : checkTreeNode 11 72 15 [1,9,0,2,4,14,7,5,8,3] [] [] t220704 = true := by
  decide +kernel
def t220703 : CertTree := (.conflictDup 2 4 7 10)
theorem t220703_ok : checkTreeNode 11 72 15 [1,9,14,2,4,0,7,5,8,3] [] [] t220703 = true := by
  decide +kernel
def t220702 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t220702_ok : checkTreeNode 11 72 15 [1,9,0,2,4,0,7,5,8,3] [14] [] t220702 = true := by
  decide +kernel
def t208582 : CertTree := (.branch false t220709 [(2,t220710)])
theorem t208582_ok : checkTreeNode 11 72 14 [1,10,0,2,4,13,9,7,5,3] [] [] t208582 = true := by
  dsimp only [t208582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220709_ok,t220710_ok]
  decide +kernel
def t208581 : CertTree := (.conflictDup 2 4 7 10)
theorem t208581_ok : checkTreeNode 11 72 14 [1,10,13,2,4,0,9,7,5,3] [] [] t208581 = true := by
  decide +kernel
def t208580 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208580_ok : checkTreeNode 11 72 14 [1,10,0,2,4,0,9,7,5,3] [13] [] t208580 = true := by
  decide +kernel
def t208579 : CertTree := (.branch false t220707 [(2,t220708)])
theorem t208579_ok : checkTreeNode 11 72 14 [1,9,0,2,4,13,11,7,5,3] [] [] t208579 = true := by
  dsimp only [t208579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220707_ok,t220708_ok]
  decide +kernel
def t208578 : CertTree := (.conflictDup 2 4 7 10)
theorem t208578_ok : checkTreeNode 11 72 14 [1,9,13,2,4,0,11,7,5,3] [] [] t208578 = true := by
  decide +kernel
def t208577 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208577_ok : checkTreeNode 11 72 14 [1,9,0,2,4,0,11,7,5,3] [13] [] t208577 = true := by
  decide +kernel
def t208576 : CertTree := (.branch false t220705 [(2,t220706)])
theorem t208576_ok : checkTreeNode 11 72 14 [1,8,0,2,4,13,11,5,7,3] [] [] t208576 = true := by
  dsimp only [t208576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220705_ok,t220706_ok]
  decide +kernel
def t208575 : CertTree := (.conflictDup 2 4 7 10)
theorem t208575_ok : checkTreeNode 11 72 14 [1,8,13,2,4,0,11,5,7,3] [] [] t208575 = true := by
  decide +kernel
def t208574 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208574_ok : checkTreeNode 11 72 14 [1,8,0,2,4,0,11,5,7,3] [13] [] t208574 = true := by
  decide +kernel
def t208573 : CertTree := (.branch false t220702 [(2,t220703),(5,t220704)])
theorem t208573_ok : checkTreeNode 11 72 14 [1,9,0,2,4,0,7,5,8,3] [] [] t208573 = true := by
  dsimp only [t208573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220702_ok,t220703_ok,t220704_ok]
  decide +kernel
def t208572 : CertTree := (.conflictDup 5 7 7 10)
theorem t208572_ok : checkTreeNode 11 72 14 [1,9,0,2,4,13,5,7,8,3] [] [] t208572 = true := by
  decide +kernel
def t208571 : CertTree := (.conflictDup 2 4 7 9)
theorem t208571_ok : checkTreeNode 11 72 14 [1,9,13,2,4,0,5,7,8,3] [] [] t208571 = true := by
  decide +kernel
def t208570 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208570_ok : checkTreeNode 11 72 14 [1,9,0,2,4,0,5,7,8,3] [13] [] t208570 = true := by
  decide +kernel
def t185669 : CertTree := (.branch false t208580 [(2,t208581),(5,t208582)])
theorem t185669_ok : checkTreeNode 11 72 13 [1,10,0,2,4,0,9,7,5,3] [] [] t185669 = true := by
  dsimp only [t185669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208580_ok,t208581_ok,t208582_ok]
  decide +kernel
def t185668 : CertTree := (.branch false t208577 [(2,t208578),(5,t208579)])
theorem t185668_ok : checkTreeNode 11 72 13 [1,9,0,2,4,0,11,7,5,3] [] [] t185668 = true := by
  dsimp only [t185668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208577_ok,t208578_ok,t208579_ok]
  decide +kernel
def t185667 : CertTree := (.conflictDup 4 6 6 8)
theorem t185667_ok : checkTreeNode 11 72 13 [1,10,0,2,4,12,7,9,5,3] [] [] t185667 = true := by
  decide +kernel
def t185666 : CertTree := (.conflictDup 2 4 7 9)
theorem t185666_ok : checkTreeNode 11 72 13 [1,10,12,2,4,0,7,9,5,3] [] [] t185666 = true := by
  decide +kernel
def t185665 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185665_ok : checkTreeNode 11 72 13 [1,10,0,2,4,0,7,9,5,3] [12] [] t185665 = true := by
  decide +kernel
def t185664 : CertTree := (.conflictDup 4 7 7 10)
theorem t185664_ok : checkTreeNode 11 72 13 [1,10,0,2,4,9,7,12,5,3] [] [] t185664 = true := by
  decide +kernel
def t185663 : CertTree := (.conflictDup 1 3 3 7)
theorem t185663_ok : checkTreeNode 11 72 13 [1,10,12,2,4,9,7,0,5,3] [] [] t185663 = true := by
  decide +kernel
def t185662 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t185662_ok : checkTreeNode 11 72 13 [1,10,0,2,4,9,7,0,5,3] [12] [] t185662 = true := by
  decide +kernel
def t185661 : CertTree := (.conflictDup 5 7 7 10)
theorem t185661_ok : checkTreeNode 11 72 13 [1,9,0,2,4,12,7,11,5,3] [] [] t185661 = true := by
  decide +kernel
def t185660 : CertTree := (.conflictDup 1 4 6 9)
theorem t185660_ok : checkTreeNode 11 72 13 [1,9,12,2,4,0,7,11,5,3] [] [] t185660 = true := by
  decide +kernel
def t185659 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185659_ok : checkTreeNode 11 72 13 [1,9,0,2,4,0,7,11,5,3] [12] [] t185659 = true := by
  decide +kernel
def t185658 : CertTree := (.conflictDup 3 6 7 9)
theorem t185658_ok : checkTreeNode 11 72 13 [1,9,0,2,4,11,7,12,5,3] [] [] t185658 = true := by
  decide +kernel
def t185657 : CertTree := (.conflictDup 2 5 5 7)
theorem t185657_ok : checkTreeNode 11 72 13 [1,9,12,2,4,11,7,0,5,3] [] [] t185657 = true := by
  decide +kernel
def t185656 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t185656_ok : checkTreeNode 11 72 13 [1,9,0,2,4,11,7,0,5,3] [12] [] t185656 = true := by
  decide +kernel
def t185655 : CertTree := (.conflictDup 1 3 7 10)
theorem t185655_ok : checkTreeNode 11 72 13 [1,9,11,2,4,0,7,12,5,3] [] [] t185655 = true := by
  decide +kernel
def t185654 : CertTree := (.conflictDup 0 4 4 7)
theorem t185654_ok : checkTreeNode 11 72 13 [1,9,11,2,4,12,7,0,5,3] [] [] t185654 = true := by
  decide +kernel
def t185653 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185653_ok : checkTreeNode 11 72 13 [1,9,11,2,4,0,7,0,5,3] [12] [] t185653 = true := by
  decide +kernel
def t185652 : CertTree := (.conflictDup 3 6 7 10)
theorem t185652_ok : checkTreeNode 11 72 13 [1,0,7,2,4,12,11,10,5,3] [] [] t185652 = true := by
  decide +kernel
def t185651 : CertTree := (.conflictDup 0 5 6 9)
theorem t185651_ok : checkTreeNode 11 72 13 [1,12,7,2,4,0,11,10,5,3] [] [] t185651 = true := by
  decide +kernel
def t185650 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t185650_ok : checkTreeNode 11 72 13 [1,0,7,2,4,0,11,10,5,3] [12] [] t185650 = true := by
  decide +kernel
def t185649 : CertTree := (.branch false t208574 [(2,t208575),(5,t208576)])
theorem t185649_ok : checkTreeNode 11 72 13 [1,8,0,2,4,0,11,5,7,3] [] [] t185649 = true := by
  dsimp only [t185649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208574_ok,t208575_ok,t208576_ok]
  decide +kernel
def t185648 : CertTree := (.advance 7 9 t208573)
theorem t185648_ok : checkTreeNode 11 72 13 [1,9,0,2,4,0,7,5,8,3] [] [] t185648 = true := by
  dsimp only [t185648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208573_ok]
  decide +kernel
def t185647 : CertTree := (.conflictDup 4 7 7 10)
theorem t185647_ok : checkTreeNode 11 72 13 [1,8,0,2,4,12,5,11,7,3] [] [] t185647 = true := by
  decide +kernel
def t185646 : CertTree := (.conflictDup 0 3 7 10)
theorem t185646_ok : checkTreeNode 11 72 13 [1,8,12,2,4,0,5,11,7,3] [] [] t185646 = true := by
  decide +kernel
def t185645 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185645_ok : checkTreeNode 11 72 13 [1,8,0,2,4,0,5,11,7,3] [12] [] t185645 = true := by
  decide +kernel
def t185644 : CertTree := (.conflictDup 3 7 7 10)
theorem t185644_ok : checkTreeNode 11 72 13 [1,8,0,2,4,11,5,12,7,3] [] [] t185644 = true := by
  decide +kernel
def t185643 : CertTree := (.conflictDup 1 3 4 7)
theorem t185643_ok : checkTreeNode 11 72 13 [1,8,12,2,4,11,5,0,7,3] [] [] t185643 = true := by
  decide +kernel
def t185642 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t185642_ok : checkTreeNode 11 72 13 [1,8,0,2,4,11,5,0,7,3] [12] [] t185642 = true := by
  decide +kernel
def t185641 : CertTree := (.branch false t208570 [(2,t208571),(5,t208572)])
theorem t185641_ok : checkTreeNode 11 72 13 [1,9,0,2,4,0,5,7,8,3] [] [] t185641 = true := by
  dsimp only [t185641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208570_ok,t208571_ok,t208572_ok]
  decide +kernel
def t154042 : CertTree := (.advance 7 9 t185669)
theorem t154042_ok : checkTreeNode 11 72 12 [1,10,0,2,4,0,9,7,5,3] [] [] t154042 = true := by
  dsimp only [t154042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185669_ok]
  decide +kernel
def t154041 : CertTree := (.advance 7 9 t185668)
theorem t154041_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,11,7,5,3] [] [] t154041 = true := by
  dsimp only [t154041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185668_ok]
  decide +kernel
def t154040 : CertTree := (.conflictDup 4 6 7 10)
theorem t154040_ok : checkTreeNode 11 72 12 [1,9,0,2,4,11,0,7,5,3] [] [] t154040 = true := by
  decide +kernel
def t154039 : CertTree := (.dual 4 [(4,p 0x1e318c)] [])
theorem t154039_ok : checkTreeNode 11 72 12 [1,9,11,2,4,0,0,7,5,3] [] [] t154039 = true := by
  decide +kernel
def t154038 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t154038_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,0,7,5,3] [11] [] t154038 = true := by
  decide +kernel
def t154037 : CertTree := (.branch false t185665 [(2,t185666),(5,t185667)])
theorem t154037_ok : checkTreeNode 11 72 12 [1,10,0,2,4,0,7,9,5,3] [] [] t154037 = true := by
  dsimp only [t154037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185665_ok,t185666_ok,t185667_ok]
  decide +kernel
def t154036 : CertTree := (.branch false t185662 [(2,t185663),(7,t185664)])
theorem t154036_ok : checkTreeNode 11 72 12 [1,10,0,2,4,9,7,0,5,3] [] [] t154036 = true := by
  dsimp only [t154036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185662_ok,t185663_ok,t185664_ok]
  decide +kernel
def t154035 : CertTree := (.branch false t185659 [(2,t185660),(5,t185661)])
theorem t154035_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,7,11,5,3] [] [] t154035 = true := by
  dsimp only [t154035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185659_ok,t185660_ok,t185661_ok]
  decide +kernel
def t154034 : CertTree := (.branch false t185656 [(2,t185657),(7,t185658)])
theorem t154034_ok : checkTreeNode 11 72 12 [1,9,0,2,4,11,7,0,5,3] [] [] t154034 = true := by
  dsimp only [t154034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185656_ok,t185657_ok,t185658_ok]
  decide +kernel
def t154033 : CertTree := (.branch false t185653 [(5,t185654),(7,t185655)])
theorem t154033_ok : checkTreeNode 11 72 12 [1,9,11,2,4,0,7,0,5,3] [] [] t154033 = true := by
  dsimp only [t154033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185653_ok,t185654_ok,t185655_ok]
  decide +kernel
def t154032 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154032_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,7,0,5,3] [11] [] t154032 = true := by
  decide +kernel
def t154031 : CertTree := (.branch false t185650 [(1,t185651),(5,t185652)])
theorem t154031_ok : checkTreeNode 11 72 12 [1,0,7,2,4,0,11,10,5,3] [] [] t154031 = true := by
  dsimp only [t154031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185650_ok,t185651_ok,t185652_ok]
  decide +kernel
def t154030 : CertTree := (.conflictDup 4 6 7 9)
theorem t154030_ok : checkTreeNode 11 72 12 [1,0,7,2,4,11,0,10,5,3] [] [] t154030 = true := by
  decide +kernel
def t154029 : CertTree := (.conflictDup 1 3 7 10)
theorem t154029_ok : checkTreeNode 11 72 12 [1,11,7,2,4,0,0,10,5,3] [] [] t154029 = true := by
  decide +kernel
def t154028 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t154028_ok : checkTreeNode 11 72 12 [1,0,7,2,4,0,0,10,5,3] [11] [] t154028 = true := by
  decide +kernel
def t154027 : CertTree := (.advance 7 9 t185649)
theorem t154027_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,11,5,7,3] [] [] t154027 = true := by
  dsimp only [t154027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185649_ok]
  decide +kernel
def t154026 : CertTree := (.conflictDup 4 6 7 10)
theorem t154026_ok : checkTreeNode 11 72 12 [1,8,0,2,4,11,0,5,7,3] [] [] t154026 = true := by
  decide +kernel
def t154025 : CertTree := (.dual 2 [(1,p 0x89a318a)] [])
theorem t154025_ok : checkTreeNode 11 72 12 [1,8,11,2,4,0,0,5,7,3] [] [] t154025 = true := by
  decide +kernel
def t154024 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t154024_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,0,5,7,3] [11] [] t154024 = true := by
  decide +kernel
def t154023 : CertTree := (.advance 6 8 t185648)
theorem t154023_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,7,5,8,3] [] [] t154023 = true := by
  dsimp only [t154023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185648_ok]
  decide +kernel
def t154022 : CertTree := (.conflictDup 5 7 7 10)
theorem t154022_ok : checkTreeNode 11 72 12 [1,8,0,2,4,11,7,5,10,3] [] [] t154022 = true := by
  decide +kernel
def t154021 : CertTree := (.conflictDup 2 4 8 10)
theorem t154021_ok : checkTreeNode 11 72 12 [1,8,11,2,4,0,7,5,10,3] [] [] t154021 = true := by
  decide +kernel
def t154020 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t154020_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,7,5,10,3] [11] [] t154020 = true := by
  decide +kernel
def t154019 : CertTree := (.conflictDup 3 6 7 10)
theorem t154019_ok : checkTreeNode 11 72 12 [1,7,0,2,4,11,10,5,9,3] [] [] t154019 = true := by
  decide +kernel
def t154018 : CertTree := (.conflictDup 2 5 7 10)
theorem t154018_ok : checkTreeNode 11 72 12 [1,7,11,2,4,0,10,5,9,3] [] [] t154018 = true := by
  decide +kernel
def t154017 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t154017_ok : checkTreeNode 11 72 12 [1,7,0,2,4,0,10,5,9,3] [11] [] t154017 = true := by
  decide +kernel
def t154016 : CertTree := (.conflictDup 4 6 7 9)
theorem t154016_ok : checkTreeNode 11 72 12 [1,7,0,2,4,11,9,5,10,3] [] [] t154016 = true := by
  decide +kernel
def t154015 : CertTree := (.conflictDup 2 4 8 10)
theorem t154015_ok : checkTreeNode 11 72 12 [1,7,11,2,4,0,9,5,10,3] [] [] t154015 = true := by
  decide +kernel
def t154014 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t154014_ok : checkTreeNode 11 72 12 [1,7,0,2,4,0,9,5,10,3] [11] [] t154014 = true := by
  decide +kernel
def t154013 : CertTree := (.branch false t185645 [(2,t185646),(5,t185647)])
theorem t154013_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,5,11,7,3] [] [] t154013 = true := by
  dsimp only [t154013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185645_ok,t185646_ok,t185647_ok]
  decide +kernel
def t154012 : CertTree := (.branch false t185642 [(2,t185643),(7,t185644)])
theorem t154012_ok : checkTreeNode 11 72 12 [1,8,0,2,4,11,5,0,7,3] [] [] t154012 = true := by
  dsimp only [t154012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185642_ok,t185643_ok,t185644_ok]
  decide +kernel
def t154011 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154011_ok : checkTreeNode 11 72 12 [1,8,11,2,4,0,5,0,7,3] [] [] t154011 = true := by
  decide +kernel
def t154010 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154010_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,5,0,7,3] [11] [] t154010 = true := by
  decide +kernel
def t154009 : CertTree := (.advance 6 8 t185641)
theorem t154009_ok : checkTreeNode 11 72 12 [1,9,0,2,4,0,5,7,8,3] [] [] t154009 = true := by
  dsimp only [t154009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185641_ok]
  decide +kernel
def t154008 : CertTree := (.conflictDup 4 7 7 10)
theorem t154008_ok : checkTreeNode 11 72 12 [1,8,0,2,4,11,5,7,10,3] [] [] t154008 = true := by
  decide +kernel
def t154007 : CertTree := (.conflictDup 2 4 8 10)
theorem t154007_ok : checkTreeNode 11 72 12 [1,8,11,2,4,0,5,7,10,3] [] [] t154007 = true := by
  decide +kernel
def t154006 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t154006_ok : checkTreeNode 11 72 12 [1,8,0,2,4,0,5,7,10,3] [11] [] t154006 = true := by
  decide +kernel
def t154005 : CertTree := (.conflictDup 3 7 7 10)
theorem t154005_ok : checkTreeNode 11 72 12 [1,7,0,2,4,11,5,10,9,3] [] [] t154005 = true := by
  decide +kernel
def t154004 : CertTree := (.conflictDup 0 3 7 9)
theorem t154004_ok : checkTreeNode 11 72 12 [1,7,11,2,4,0,5,10,9,3] [] [] t154004 = true := by
  decide +kernel
def t154003 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t154003_ok : checkTreeNode 11 72 12 [1,7,0,2,4,0,5,10,9,3] [11] [] t154003 = true := by
  decide +kernel
def t154002 : CertTree := (.conflictDup 3 6 6 8)
theorem t154002_ok : checkTreeNode 11 72 12 [1,7,0,2,4,10,5,11,9,3] [] [] t154002 = true := by
  decide +kernel
def t154001 : CertTree := (.conflictDup 0 3 4 7)
theorem t154001_ok : checkTreeNode 11 72 12 [1,7,11,2,4,10,5,0,9,3] [] [] t154001 = true := by
  decide +kernel
def t154000 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154000_ok : checkTreeNode 11 72 12 [1,7,0,2,4,10,5,0,9,3] [11] [] t154000 = true := by
  decide +kernel
def t153999 : CertTree := (.conflictDup 3 7 7 10)
theorem t153999_ok : checkTreeNode 11 72 12 [1,7,0,2,4,11,5,9,10,3] [] [] t153999 = true := by
  decide +kernel
def t153998 : CertTree := (.conflictDup 2 4 8 10)
theorem t153998_ok : checkTreeNode 11 72 12 [1,7,11,2,4,0,5,9,10,3] [] [] t153998 = true := by
  decide +kernel
def t153997 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t153997_ok : checkTreeNode 11 72 12 [1,7,0,2,4,0,5,9,10,3] [11] [] t153997 = true := by
  decide +kernel
def t116348 : CertTree := (.conflictDup 3 6 6 8)
theorem t116348_ok : checkTreeNode 11 72 11 [1,0,0,2,4,10,9,7,5,3] [] [] t116348 = true := by
  decide +kernel
def t116347 : CertTree := (.conflictDup 2 4 7 9)
theorem t116347_ok : checkTreeNode 11 72 11 [1,0,10,2,4,0,9,7,5,3] [] [] t116347 = true := by
  decide +kernel
def t116346 : CertTree := (.advance 0 2 t154042)
theorem t116346_ok : checkTreeNode 11 72 11 [1,10,0,2,4,0,9,7,5,3] [] [] t116346 = true := by
  dsimp only [t116346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154042_ok]
  decide +kernel
def t116345 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t116345_ok : checkTreeNode 11 72 11 [1,0,0,2,4,0,9,7,5,3] [10] [] t116345 = true := by
  decide +kernel
def t116344 : CertTree := (.branch false t154038 [(2,t154039),(5,t154040),(6,t154041)])
theorem t116344_ok : checkTreeNode 11 72 11 [1,9,0,2,4,0,0,7,5,3] [] [] t116344 = true := by
  dsimp only [t116344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154038_ok,t154039_ok,t154040_ok,t154041_ok]
  decide +kernel
def t116343 : CertTree := (.conflictDup 5 7 7 10)
theorem t116343_ok : checkTreeNode 11 72 11 [1,0,0,2,4,10,7,9,5,3] [] [] t116343 = true := by
  decide +kernel
def t116342 : CertTree := (.conflictDup 2 5 6 8)
theorem t116342_ok : checkTreeNode 11 72 11 [1,0,10,2,4,0,7,9,5,3] [] [] t116342 = true := by
  decide +kernel
def t116341 : CertTree := (.advance 0 2 t154037)
theorem t116341_ok : checkTreeNode 11 72 11 [1,10,0,2,4,0,7,9,5,3] [] [] t116341 = true := by
  dsimp only [t116341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154037_ok]
  decide +kernel
def t116340 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t116340_ok : checkTreeNode 11 72 11 [1,0,0,2,4,0,7,9,5,3] [10] [] t116340 = true := by
  decide +kernel
def t116339 : CertTree := (.conflictDup 3 6 7 9)
theorem t116339_ok : checkTreeNode 11 72 11 [1,0,0,2,4,9,7,10,5,3] [] [] t116339 = true := by
  decide +kernel
def t116338 : CertTree := (.conflictDup 2 5 5 7)
theorem t116338_ok : checkTreeNode 11 72 11 [1,0,10,2,4,9,7,0,5,3] [] [] t116338 = true := by
  decide +kernel
def t116337 : CertTree := (.advance 0 2 t154036)
theorem t116337_ok : checkTreeNode 11 72 11 [1,10,0,2,4,9,7,0,5,3] [] [] t116337 = true := by
  dsimp only [t116337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154036_ok]
  decide +kernel
def t116336 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t116336_ok : checkTreeNode 11 72 11 [1,0,0,2,4,9,7,0,5,3] [10] [] t116336 = true := by
  decide +kernel
def t116335 : CertTree := (.conflictDup 2 5 7 9)
theorem t116335_ok : checkTreeNode 11 72 11 [1,0,9,2,4,0,7,10,5,3] [] [] t116335 = true := by
  decide +kernel
def t116334 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t116334_ok : checkTreeNode 11 72 11 [1,0,9,2,4,10,7,0,5,3] [] [] t116334 = true := by
  decide +kernel
def t116333 : CertTree := (.conflictDup 0 2 2 4)
theorem t116333_ok : checkTreeNode 11 72 11 [1,10,9,2,4,0,7,0,5,3] [] [] t116333 = true := by
  decide +kernel
def t116332 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t116332_ok : checkTreeNode 11 72 11 [1,0,9,2,4,0,7,0,5,3] [10] [] t116332 = true := by
  decide +kernel
def t116331 : CertTree := (.branch false t154032 [(2,t154033),(5,t154034),(7,t154035)])
theorem t116331_ok : checkTreeNode 11 72 11 [1,9,0,2,4,0,7,0,5,3] [] [] t116331 = true := by
  dsimp only [t116331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154032_ok,t154033_ok,t154034_ok,t154035_ok]
  decide +kernel
def t116330 : CertTree := (.conflictDup 5 7 7 10)
theorem t116330_ok : checkTreeNode 11 72 11 [1,0,0,2,4,7,10,9,5,3] [] [] t116330 = true := by
  decide +kernel
def t116329 : CertTree := (.dual 20 [(1,p 0xa94730a39441c81ce31a3082),(5,p 0x1ce70a1082)] [])
theorem t116329_ok : checkTreeNode 11 72 11 [1,0,10,2,4,7,0,9,5,3] [] [] t116329 = true := by
  decide +kernel
def t116328 : CertTree := (.conflictDup 0 2 4 6)
theorem t116328_ok : checkTreeNode 11 72 11 [1,10,0,2,4,7,0,9,5,3] [] [] t116328 = true := by
  decide +kernel
def t116327 : CertTree := (.dual 20 [(1,p 0x1528e614728839079a3082),(5,p 0x739c38a1082)] [])
theorem t116327_ok : checkTreeNode 11 72 11 [1,0,0,2,4,7,0,9,5,3] [10] [] t116327 = true := by
  decide +kernel
def t116326 : CertTree := (.dual 9998 [(769,p 0x79a3082),(1154,p 0xa1082)] [])
theorem t116326_ok : checkTreeNode 11 72 11 [1,0,0,2,4,7,9,10,5,3] [] [] t116326 = true := by
  decide +kernel
def t116325 : CertTree := (.conflictDup 2 5 5 7)
theorem t116325_ok : checkTreeNode 11 72 11 [1,0,10,2,4,7,9,0,5,3] [] [] t116325 = true := by
  decide +kernel
def t116324 : CertTree := (.conflictDup 0 2 4 6)
theorem t116324_ok : checkTreeNode 11 72 11 [1,10,0,2,4,7,9,0,5,3] [] [] t116324 = true := by
  decide +kernel
def t116323 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t116323_ok : checkTreeNode 11 72 11 [1,0,0,2,4,7,9,0,5,3] [10] [] t116323 = true := by
  decide +kernel
def t116322 : CertTree := (.branch false t154028 [(1,t154029),(5,t154030),(6,t154031)])
theorem t116322_ok : checkTreeNode 11 72 11 [1,0,7,2,4,0,0,10,5,3] [] [] t116322 = true := by
  dsimp only [t116322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154028_ok,t154029_ok,t154030_ok,t154031_ok]
  decide +kernel
def t116321 : CertTree := (.dual 8 [(1,p 0x2a520e3c7314398818c3162882),(1,p 0x8420318c)] [])
theorem t116321_ok : checkTreeNode 11 72 11 [1,0,7,2,4,0,10,0,5,3] [] [] t116321 = true := by
  decide +kernel
def t116320 : CertTree := (.dual 10 [(1,p 0x2aa90730739439c81ce3162882),(1,p 0x131ce70a1082)] [])
theorem t116320_ok : checkTreeNode 11 72 11 [1,0,7,2,4,10,0,0,5,3] [] [] t116320 = true := by
  decide +kernel
def t116319 : CertTree := (.dual 6 [(1,p 0xaaa78e62863103186)] [])
theorem t116319_ok : checkTreeNode 11 72 11 [1,10,7,2,4,0,0,0,5,3] [] [] t116319 = true := by
  decide +kernel
def t116318 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t116318_ok : checkTreeNode 11 72 11 [1,0,7,2,4,0,0,0,5,3] [10] [] t116318 = true := by
  decide +kernel
def t116317 : CertTree := (.branch false t154024 [(2,t154025),(5,t154026),(6,t154027)])
theorem t116317_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,0,5,7,3] [] [] t116317 = true := by
  dsimp only [t116317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154024_ok,t154025_ok,t154026_ok,t154027_ok]
  decide +kernel
def t116316 : CertTree := (.advance 8 10 t154023)
theorem t116316_ok : checkTreeNode 11 72 11 [1,9,0,2,4,0,7,5,8,3] [] [] t116316 = true := by
  dsimp only [t116316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154023_ok]
  decide +kernel
def t116315 : CertTree := (.branch false t154020 [(2,t154021),(5,t154022)])
theorem t116315_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,7,5,10,3] [] [] t116315 = true := by
  dsimp only [t116315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154020_ok,t154021_ok,t154022_ok]
  decide +kernel
def t116314 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t116314_ok : checkTreeNode 11 72 11 [1,8,0,2,4,10,7,5,0,3] [] [] t116314 = true := by
  decide +kernel
def t116313 : CertTree := (.conflictDup 2 4 6 8)
theorem t116313_ok : checkTreeNode 11 72 11 [1,8,10,2,4,0,7,5,0,3] [] [] t116313 = true := by
  decide +kernel
def t116312 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116312_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,7,5,0,3] [10] [] t116312 = true := by
  decide +kernel
def t116311 : CertTree := (.conflictDup 3 6 8 10)
theorem t116311_ok : checkTreeNode 11 72 11 [1,8,0,2,4,7,0,5,10,3] [] [] t116311 = true := by
  decide +kernel
def t116310 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2),(1,p 0x5252)] [])
theorem t116310_ok : checkTreeNode 11 72 11 [1,8,0,2,4,7,10,5,0,3] [] [] t116310 = true := by
  decide +kernel
def t116309 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t116309_ok : checkTreeNode 11 72 11 [1,8,10,2,4,7,0,5,0,3] [] [] t116309 = true := by
  decide +kernel
def t116308 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116308_ok : checkTreeNode 11 72 11 [1,8,0,2,4,7,0,5,0,3] [10] [] t116308 = true := by
  decide +kernel
def t116307 : CertTree := (.branch false t154017 [(2,t154018),(5,t154019)])
theorem t116307_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,10,5,9,3] [] [] t116307 = true := by
  dsimp only [t116307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154017_ok,t154018_ok,t154019_ok]
  decide +kernel
def t116306 : CertTree := (.conflictDup 4 6 7 9)
theorem t116306_ok : checkTreeNode 11 72 11 [1,7,0,2,4,10,0,5,9,3] [] [] t116306 = true := by
  decide +kernel
def t116305 : CertTree := (.conflictDup 2 4 8 10)
theorem t116305_ok : checkTreeNode 11 72 11 [1,7,10,2,4,0,0,5,9,3] [] [] t116305 = true := by
  decide +kernel
def t116304 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t116304_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,0,5,9,3] [10] [] t116304 = true := by
  decide +kernel
def t116303 : CertTree := (.branch false t154014 [(2,t154015),(5,t154016)])
theorem t116303_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,9,5,10,3] [] [] t116303 = true := by
  dsimp only [t116303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154014_ok,t154015_ok,t154016_ok]
  decide +kernel
def t116302 : CertTree := (.conflictDup 4 6 6 8)
theorem t116302_ok : checkTreeNode 11 72 11 [1,7,0,2,4,10,9,5,0,3] [] [] t116302 = true := by
  decide +kernel
def t116301 : CertTree := (.dual 5 [(1,p 0x54a4a04a4e4463143188)] [])
theorem t116301_ok : checkTreeNode 11 72 11 [1,7,10,2,4,0,9,5,0,3] [] [] t116301 = true := by
  decide +kernel
def t116300 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116300_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,9,5,0,3] [10] [] t116300 = true := by
  decide +kernel
def t116299 : CertTree := (.conflictDup 4 6 8 10)
theorem t116299_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,0,5,10,3] [] [] t116299 = true := by
  decide +kernel
def t116298 : CertTree := (.conflictDup 3 6 6 8)
theorem t116298_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,10,5,0,3] [] [] t116298 = true := by
  decide +kernel
def t116297 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t116297_ok : checkTreeNode 11 72 11 [1,7,10,2,4,9,0,5,0,3] [] [] t116297 = true := by
  decide +kernel
def t116296 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116296_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,0,5,0,3] [10] [] t116296 = true := by
  decide +kernel
def t116295 : CertTree := (.branch false t154010 [(2,t154011),(5,t154012),(7,t154013)])
theorem t116295_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,5,0,7,3] [] [] t116295 = true := by
  dsimp only [t116295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154010_ok,t154011_ok,t154012_ok,t154013_ok]
  decide +kernel
def t116294 : CertTree := (.advance 8 10 t154009)
theorem t116294_ok : checkTreeNode 11 72 11 [1,9,0,2,4,0,5,7,8,3] [] [] t116294 = true := by
  dsimp only [t116294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154009_ok]
  decide +kernel
def t116293 : CertTree := (.branch false t154006 [(2,t154007),(5,t154008)])
theorem t116293_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,5,7,10,3] [] [] t116293 = true := by
  dsimp only [t116293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154006_ok,t154007_ok,t154008_ok]
  decide +kernel
def t116292 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t116292_ok : checkTreeNode 11 72 11 [1,8,0,2,4,10,5,7,0,3] [] [] t116292 = true := by
  decide +kernel
def t116291 : CertTree := (.conflictDup 2 4 6 8)
theorem t116291_ok : checkTreeNode 11 72 11 [1,8,10,2,4,0,5,7,0,3] [] [] t116291 = true := by
  decide +kernel
def t116290 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116290_ok : checkTreeNode 11 72 11 [1,8,0,2,4,0,5,7,0,3] [10] [] t116290 = true := by
  decide +kernel
def t116289 : CertTree := (.branch false t154003 [(2,t154004),(5,t154005)])
theorem t116289_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,5,10,9,3] [] [] t116289 = true := by
  dsimp only [t116289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154003_ok,t154004_ok,t154005_ok]
  decide +kernel
def t116288 : CertTree := (.branch false t154000 [(2,t154001),(7,t154002)])
theorem t116288_ok : checkTreeNode 11 72 11 [1,7,0,2,4,10,5,0,9,3] [] [] t116288 = true := by
  dsimp only [t116288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154000_ok,t154001_ok,t154002_ok]
  decide +kernel
def t116287 : CertTree := (.conflictDup 2 4 8 10)
theorem t116287_ok : checkTreeNode 11 72 11 [1,7,10,2,4,0,5,0,9,3] [] [] t116287 = true := by
  decide +kernel
def t116286 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t116286_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,5,0,9,3] [10] [] t116286 = true := by
  decide +kernel
def t116285 : CertTree := (.branch false t153997 [(2,t153998),(5,t153999)])
theorem t116285_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,5,9,10,3] [] [] t116285 = true := by
  dsimp only [t116285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153997_ok,t153998_ok,t153999_ok]
  decide +kernel
def t116284 : CertTree := (.conflictDup 4 6 6 8)
theorem t116284_ok : checkTreeNode 11 72 11 [1,7,0,2,4,10,5,9,0,3] [] [] t116284 = true := by
  decide +kernel
def t116283 : CertTree := (.dual 10002 [(556,p 0xa94940a49c88e62863103186),(555,p 0x54a4a0524e4473143188),(556,p 0x2a52503c73143188)] [])
theorem t116283_ok : checkTreeNode 11 72 11 [1,7,10,2,4,0,5,9,0,3] [] [] t116283 = true := by
  decide +kernel
def t116282 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116282_ok : checkTreeNode 11 72 11 [1,7,0,2,4,0,5,9,0,3] [10] [] t116282 = true := by
  decide +kernel
def t116281 : CertTree := (.conflictDup 4 6 8 10)
theorem t116281_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,5,0,10,3] [] [] t116281 = true := by
  decide +kernel
def t116280 : CertTree := (.conflictDup 3 6 6 8)
theorem t116280_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,5,10,0,3] [] [] t116280 = true := by
  decide +kernel
def t116279 : CertTree := (.conflictDup 0 3 4 7)
theorem t116279_ok : checkTreeNode 11 72 11 [1,7,10,2,4,9,5,0,0,3] [] [] t116279 = true := by
  decide +kernel
def t116278 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t116278_ok : checkTreeNode 11 72 11 [1,7,0,2,4,9,5,0,0,3] [10] [] t116278 = true := by
  decide +kernel
def t77851 : CertTree := (.branch false t116345 [(1,t116346),(2,t116347),(5,t116348)])
theorem t77851_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,9,7,5,3] [] [] t77851 = true := by
  dsimp only [t77851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116345_ok,t116346_ok,t116347_ok,t116348_ok]
  decide +kernel
def t77850 : CertTree := (.conflictDup 3 6 7 10)
theorem t77850_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,0,7,5,3] [] [] t77850 = true := by
  decide +kernel
def t77849 : CertTree := (.conflictDup 2 5 7 10)
theorem t77849_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,0,7,5,3] [] [] t77849 = true := by
  decide +kernel
def t77848 : CertTree := (.advance 0 2 t116344)
theorem t77848_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,0,7,5,3] [] [] t77848 = true := by
  dsimp only [t77848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116344_ok]
  decide +kernel
def t77847 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t77847_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,0,7,5,3] [9] [] t77847 = true := by
  decide +kernel
def t77846 : CertTree := (.branch false t116340 [(1,t116341),(2,t116342),(5,t116343)])
theorem t77846_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,7,9,5,3] [] [] t77846 = true := by
  dsimp only [t77846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116340_ok,t116341_ok,t116342_ok,t116343_ok]
  decide +kernel
def t77845 : CertTree := (.branch false t116336 [(1,t116337),(2,t116338),(7,t116339)])
theorem t77845_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,7,0,5,3] [] [] t77845 = true := by
  dsimp only [t77845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116336_ok,t116337_ok,t116338_ok,t116339_ok]
  decide +kernel
def t77844 : CertTree := (.branch false t116332 [(1,t116333),(5,t116334),(7,t116335)])
theorem t77844_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,7,0,5,3] [] [] t77844 = true := by
  dsimp only [t77844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116332_ok,t116333_ok,t116334_ok,t116335_ok]
  decide +kernel
def t77843 : CertTree := (.advance 0 2 t116331)
theorem t77843_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,7,0,5,3] [] [] t77843 = true := by
  dsimp only [t77843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116331_ok]
  decide +kernel
def t77842 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t77842_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,7,0,5,3] [9] [] t77842 = true := by
  decide +kernel
def t77841 : CertTree := (.branch false t116327 [(1,t116328),(2,t116329),(6,t116330)])
theorem t77841_ok : checkTreeNode 11 72 10 [1,0,0,2,4,7,0,9,5,3] [] [] t77841 = true := by
  dsimp only [t77841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116327_ok,t116328_ok,t116329_ok,t116330_ok]
  decide +kernel
def t77840 : CertTree := (.branch false t116323 [(1,t116324),(2,t116325),(7,t116326)])
theorem t77840_ok : checkTreeNode 11 72 10 [1,0,0,2,4,7,9,0,5,3] [] [] t77840 = true := by
  dsimp only [t77840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116323_ok,t116324_ok,t116325_ok,t116326_ok]
  decide +kernel
def t77839 : CertTree := (.conflictDup 2 4 4 6)
theorem t77839_ok : checkTreeNode 11 72 10 [1,0,9,2,4,7,0,0,5,3] [] [] t77839 = true := by
  decide +kernel
def t77838 : CertTree := (.dual 2 [(1,p 0x44739c20c6),(1,p 0x2239ce)] [])
theorem t77838_ok : checkTreeNode 11 72 10 [1,9,0,2,4,7,0,0,5,3] [] [] t77838 = true := by
  decide +kernel
def t77837 : CertTree := (.dual 8 [(1,p 0x2aa9073073945922082),(1,p 0x44739c38a1082)] [])
theorem t77837_ok : checkTreeNode 11 72 10 [1,0,0,2,4,7,0,0,5,3] [9] [] t77837 = true := by
  decide +kernel
def t77836 : CertTree := (.branch false t116318 [(1,t116319),(5,t116320),(6,t116321),(7,t116322)])
theorem t77836_ok : checkTreeNode 11 72 10 [1,0,7,2,4,0,0,0,5,3] [] [] t77836 = true := by
  dsimp only [t77836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116318_ok,t116319_ok,t116320_ok,t116321_ok,t116322_ok]
  decide +kernel
def t77835 : CertTree := (.conflictDup 3 6 7 10)
theorem t77835_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,8,5,7,3] [] [] t77835 = true := by
  decide +kernel
def t77834 : CertTree := (.conflictDup 2 5 7 10)
theorem t77834_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,8,5,7,3] [] [] t77834 = true := by
  decide +kernel
def t77833 : CertTree := (.conflictDup 0 2 8 10)
theorem t77833_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,8,5,7,3] [] [] t77833 = true := by
  decide +kernel
def t77832 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77832_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,8,5,7,3] [9] [] t77832 = true := by
  decide +kernel
def t77831 : CertTree := (.advance 8 10 t116317)
theorem t77831_ok : checkTreeNode 11 72 10 [1,8,0,2,4,0,0,5,7,3] [] [] t77831 = true := by
  dsimp only [t77831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116317_ok]
  decide +kernel
def t77830 : CertTree := (.conflictDup 5 7 7 10)
theorem t77830_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,7,5,8,3] [] [] t77830 = true := by
  decide +kernel
def t77829 : CertTree := (.conflictDup 2 4 8 10)
theorem t77829_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,7,5,8,3] [] [] t77829 = true := by
  decide +kernel
def t77828 : CertTree := (.advance 0 2 t116316)
theorem t77828_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,7,5,8,3] [] [] t77828 = true := by
  dsimp only [t77828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116316_ok]
  decide +kernel
def t77827 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77827_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,7,5,8,3] [9] [] t77827 = true := by
  decide +kernel
def t77826 : CertTree := (.branch false t116312 [(2,t116313),(5,t116314),(8,t116315)])
theorem t77826_ok : checkTreeNode 11 72 10 [1,8,0,2,4,0,7,5,0,3] [] [] t77826 = true := by
  dsimp only [t77826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116312_ok,t116313_ok,t116314_ok,t116315_ok]
  decide +kernel
def t77825 : CertTree := (.branch false t116308 [(2,t116309),(6,t116310),(8,t116311)])
theorem t77825_ok : checkTreeNode 11 72 10 [1,8,0,2,4,7,0,5,0,3] [] [] t77825 = true := by
  dsimp only [t77825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116308_ok,t116309_ok,t116310_ok,t116311_ok]
  decide +kernel
def t77824 : CertTree := (.branch false t116304 [(2,t116305),(5,t116306),(6,t116307)])
theorem t77824_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,0,5,9,3] [] [] t77824 = true := by
  dsimp only [t77824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116304_ok,t116305_ok,t116306_ok,t116307_ok]
  decide +kernel
def t77823 : CertTree := (.branch false t116300 [(2,t116301),(5,t116302),(8,t116303)])
theorem t77823_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,9,5,0,3] [] [] t77823 = true := by
  dsimp only [t77823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116300_ok,t116301_ok,t116302_ok,t116303_ok]
  decide +kernel
def t77822 : CertTree := (.branch false t116296 [(2,t116297),(6,t116298),(8,t116299)])
theorem t77822_ok : checkTreeNode 11 72 10 [1,7,0,2,4,9,0,5,0,3] [] [] t77822 = true := by
  dsimp only [t77822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116296_ok,t116297_ok,t116298_ok,t116299_ok]
  decide +kernel
def t77821 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t77821_ok : checkTreeNode 11 72 10 [1,7,9,2,4,0,0,5,0,3] [] [] t77821 = true := by
  decide +kernel
def t77820 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t77820_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,0,5,0,3] [9] [] t77820 = true := by
  decide +kernel
def t77819 : CertTree := (.conflictDup 4 7 7 10)
theorem t77819_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,5,8,7,3] [] [] t77819 = true := by
  decide +kernel
def t77818 : CertTree := (.conflictDup 2 5 7 9)
theorem t77818_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,5,8,7,3] [] [] t77818 = true := by
  decide +kernel
def t77817 : CertTree := (.conflictDup 0 2 8 10)
theorem t77817_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,5,8,7,3] [] [] t77817 = true := by
  decide +kernel
def t77816 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77816_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,5,8,7,3] [9] [] t77816 = true := by
  decide +kernel
def t77815 : CertTree := (.conflictDup 3 7 7 10)
theorem t77815_ok : checkTreeNode 11 72 10 [1,0,0,2,4,8,5,9,7,3] [] [] t77815 = true := by
  decide +kernel
def t77814 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t77814_ok : checkTreeNode 11 72 10 [1,0,9,2,4,8,5,0,7,3] [] [] t77814 = true := by
  decide +kernel
def t77813 : CertTree := (.conflictDup 0 2 8 10)
theorem t77813_ok : checkTreeNode 11 72 10 [1,9,0,2,4,8,5,0,7,3] [] [] t77813 = true := by
  decide +kernel
def t77812 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t77812_ok : checkTreeNode 11 72 10 [1,0,0,2,4,8,5,0,7,3] [9] [] t77812 = true := by
  decide +kernel
def t77811 : CertTree := (.advance 8 10 t116295)
theorem t77811_ok : checkTreeNode 11 72 10 [1,8,0,2,4,0,5,0,7,3] [] [] t77811 = true := by
  dsimp only [t77811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116295_ok]
  decide +kernel
def t77810 : CertTree := (.conflictDup 4 7 7 10)
theorem t77810_ok : checkTreeNode 11 72 10 [1,0,0,2,4,9,5,7,8,3] [] [] t77810 = true := by
  decide +kernel
def t77809 : CertTree := (.conflictDup 2 4 8 10)
theorem t77809_ok : checkTreeNode 11 72 10 [1,0,9,2,4,0,5,7,8,3] [] [] t77809 = true := by
  decide +kernel
def t77808 : CertTree := (.advance 0 2 t116294)
theorem t77808_ok : checkTreeNode 11 72 10 [1,9,0,2,4,0,5,7,8,3] [] [] t77808 = true := by
  dsimp only [t77808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116294_ok]
  decide +kernel
def t77807 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77807_ok : checkTreeNode 11 72 10 [1,0,0,2,4,0,5,7,8,3] [9] [] t77807 = true := by
  decide +kernel
def t77806 : CertTree := (.branch false t116290 [(2,t116291),(5,t116292),(8,t116293)])
theorem t77806_ok : checkTreeNode 11 72 10 [1,8,0,2,4,0,5,7,0,3] [] [] t77806 = true := by
  dsimp only [t77806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116290_ok,t116291_ok,t116292_ok,t116293_ok]
  decide +kernel
def t77805 : CertTree := (.branch false t116286 [(2,t116287),(5,t116288),(7,t116289)])
theorem t77805_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,5,0,9,3] [] [] t77805 = true := by
  dsimp only [t77805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116286_ok,t116287_ok,t116288_ok,t116289_ok]
  decide +kernel
def t77804 : CertTree := (.branch false t116282 [(2,t116283),(5,t116284),(8,t116285)])
theorem t77804_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,5,9,0,3] [] [] t77804 = true := by
  dsimp only [t77804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116282_ok,t116283_ok,t116284_ok,t116285_ok]
  decide +kernel
def t77803 : CertTree := (.branch false t116278 [(2,t116279),(7,t116280),(8,t116281)])
theorem t77803_ok : checkTreeNode 11 72 10 [1,7,0,2,4,9,5,0,0,3] [] [] t77803 = true := by
  dsimp only [t77803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116278_ok,t116279_ok,t116280_ok,t116281_ok]
  decide +kernel
def t77802 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t77802_ok : checkTreeNode 11 72 10 [1,7,9,2,4,0,5,0,0,3] [] [] t77802 = true := by
  decide +kernel
def t77801 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t77801_ok : checkTreeNode 11 72 10 [1,7,0,2,4,0,5,0,0,3] [9] [] t77801 = true := by
  decide +kernel
def t44575 : CertTree := (.branch false t77847 [(1,t77848),(2,t77849),(5,t77850),(6,t77851)])
theorem t44575_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,0,7,5,3] [] [] t44575 = true := by
  dsimp only [t44575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77847_ok,t77848_ok,t77849_ok,t77850_ok,t77851_ok]
  decide +kernel
def t44574 : CertTree := (.branch false t77842 [(1,t77843),(2,t77844),(5,t77845),(7,t77846)])
theorem t44574_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,7,0,5,3] [] [] t44574 = true := by
  dsimp only [t44574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77842_ok,t77843_ok,t77844_ok,t77845_ok,t77846_ok]
  decide +kernel
def t44573 : CertTree := (.branch false t77837 [(1,t77838),(2,t77839),(6,t77840),(7,t77841)])
theorem t44573_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,0,0,5,3] [] [] t44573 = true := by
  dsimp only [t44573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77837_ok,t77838_ok,t77839_ok,t77840_ok,t77841_ok]
  decide +kernel
def t44572 : CertTree := (.advance 2 4 t77836)
theorem t44572_ok : checkTreeNode 11 72 9 [1,0,7,2,4,0,0,0,5,3] [] [] t44572 = true := by
  dsimp only [t44572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77836_ok]
  decide +kernel
def t44571 : CertTree := (.branch false t77832 [(1,t77833),(2,t77834),(5,t77835)])
theorem t44571_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,8,5,7,3] [] [] t44571 = true := by
  dsimp only [t44571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77832_ok,t77833_ok,t77834_ok,t77835_ok]
  decide +kernel
def t44570 : CertTree := (.conflictDup 4 6 7 9)
theorem t44570_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,0,5,7,3] [] [] t44570 = true := by
  decide +kernel
def t44569 : CertTree := (.conflictDup 2 4 8 10)
theorem t44569_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,0,5,7,3] [] [] t44569 = true := by
  decide +kernel
def t44568 : CertTree := (.advance 0 2 t77831)
theorem t44568_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,0,5,7,3] [] [] t44568 = true := by
  dsimp only [t44568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77831_ok]
  decide +kernel
def t44567 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t44567_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,0,5,7,3] [8] [] t44567 = true := by
  decide +kernel
def t44566 : CertTree := (.branch false t77827 [(1,t77828),(2,t77829),(5,t77830)])
theorem t44566_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,7,5,8,3] [] [] t44566 = true := by
  dsimp only [t44566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77827_ok,t77828_ok,t77829_ok,t77830_ok]
  decide +kernel
def t44565 : CertTree := (.conflictDup 4 6 6 8)
theorem t44565_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,7,5,0,3] [] [] t44565 = true := by
  decide +kernel
def t44564 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t44564_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,7,5,0,3] [] [] t44564 = true := by
  decide +kernel
def t44563 : CertTree := (.advance 0 2 t77826)
theorem t44563_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,7,5,0,3] [] [] t44563 = true := by
  dsimp only [t44563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77826_ok]
  decide +kernel
def t44562 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t44562_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,7,5,0,3] [8] [] t44562 = true := by
  decide +kernel
def t44561 : CertTree := (.conflictDup 4 6 8 10)
theorem t44561_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,0,5,8,3] [] [] t44561 = true := by
  decide +kernel
def t44560 : CertTree := (.conflictDup 3 6 6 8)
theorem t44560_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,8,5,0,3] [] [] t44560 = true := by
  decide +kernel
def t44559 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t44559_ok : checkTreeNode 11 72 9 [1,0,8,2,4,7,0,5,0,3] [] [] t44559 = true := by
  decide +kernel
def t44558 : CertTree := (.advance 0 2 t77825)
theorem t44558_ok : checkTreeNode 11 72 9 [1,8,0,2,4,7,0,5,0,3] [] [] t44558 = true := by
  dsimp only [t44558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77825_ok]
  decide +kernel
def t44557 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t44557_ok : checkTreeNode 11 72 9 [1,0,0,2,4,7,0,5,0,3] [8] [] t44557 = true := by
  decide +kernel
def t44556 : CertTree := (.branch false t77820 [(2,t77821),(5,t77822),(6,t77823),(8,t77824)])
theorem t44556_ok : checkTreeNode 11 72 9 [1,7,0,2,4,0,0,5,0,3] [] [] t44556 = true := by
  dsimp only [t44556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77820_ok,t77821_ok,t77822_ok,t77823_ok,t77824_ok]
  decide +kernel
def t44555 : CertTree := (.branch false t77816 [(1,t77817),(2,t77818),(5,t77819)])
theorem t44555_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,5,8,7,3] [] [] t44555 = true := by
  dsimp only [t44555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77816_ok,t77817_ok,t77818_ok,t77819_ok]
  decide +kernel
def t44554 : CertTree := (.branch false t77812 [(1,t77813),(2,t77814),(7,t77815)])
theorem t44554_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,5,0,7,3] [] [] t44554 = true := by
  dsimp only [t44554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77812_ok,t77813_ok,t77814_ok,t77815_ok]
  decide +kernel
def t44553 : CertTree := (.conflictDup 2 4 8 10)
theorem t44553_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,5,0,7,3] [] [] t44553 = true := by
  decide +kernel
def t44552 : CertTree := (.advance 0 2 t77811)
theorem t44552_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,5,0,7,3] [] [] t44552 = true := by
  dsimp only [t44552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77811_ok]
  decide +kernel
def t44551 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t44551_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,5,0,7,3] [8] [] t44551 = true := by
  decide +kernel
def t44550 : CertTree := (.branch false t77807 [(1,t77808),(2,t77809),(5,t77810)])
theorem t44550_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,5,7,8,3] [] [] t44550 = true := by
  dsimp only [t44550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77807_ok,t77808_ok,t77809_ok,t77810_ok]
  decide +kernel
def t44549 : CertTree := (.conflictDup 4 6 6 8)
theorem t44549_ok : checkTreeNode 11 72 9 [1,0,0,2,4,8,5,7,0,3] [] [] t44549 = true := by
  decide +kernel
def t44548 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t44548_ok : checkTreeNode 11 72 9 [1,0,8,2,4,0,5,7,0,3] [] [] t44548 = true := by
  decide +kernel
def t44547 : CertTree := (.advance 0 2 t77806)
theorem t44547_ok : checkTreeNode 11 72 9 [1,8,0,2,4,0,5,7,0,3] [] [] t44547 = true := by
  dsimp only [t44547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77806_ok]
  decide +kernel
def t44546 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t44546_ok : checkTreeNode 11 72 9 [1,0,0,2,4,0,5,7,0,3] [8] [] t44546 = true := by
  decide +kernel
def t44545 : CertTree := (.branch false t77801 [(2,t77802),(5,t77803),(7,t77804),(8,t77805)])
theorem t44545_ok : checkTreeNode 11 72 9 [1,7,0,2,4,0,5,0,0,3] [] [] t44545 = true := by
  dsimp only [t44545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77801_ok,t77802_ok,t77803_ok,t77804_ok,t77805_ok]
  decide +kernel
def t44544 : CertTree := (.conflictDup 3 6 8 10)
theorem t44544_ok : checkTreeNode 11 72 9 [1,0,0,2,4,5,0,7,8,3] [] [] t44544 = true := by
  decide +kernel
def t44543 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44543_ok : checkTreeNode 11 72 9 [1,0,0,2,4,5,8,7,0,3] [] [] t44543 = true := by
  decide +kernel
def t44542 : CertTree := (.dual 10002 [(294,p 0x54a4a0a94730839441c820e31a3082),(1177,p 0x1529282241cc1ce5122082)] [])
theorem t44542_ok : checkTreeNode 11 72 9 [1,0,8,2,4,5,0,7,0,3] [] [] t44542 = true := by
  decide +kernel
def t44541 : CertTree := (.conflictDup 0 2 4 6)
theorem t44541_ok : checkTreeNode 11 72 9 [1,8,0,2,4,5,0,7,0,3] [] [] t44541 = true := by
  decide +kernel
def t44540 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t44540_ok : checkTreeNode 11 72 9 [1,0,0,2,4,5,0,7,0,3] [8] [] t44540 = true := by
  decide +kernel
def t21838 : CertTree := (.advance 8 10 t44575)
theorem t21838_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,7,5,3] [] [] t21838 = true := by
  dsimp only [t21838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44575_ok]
  decide +kernel
def t21837 : CertTree := (.advance 8 10 t44574)
theorem t21837_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,7,0,5,3] [] [] t21837 = true := by
  dsimp only [t21837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44574_ok]
  decide +kernel
def t21836 : CertTree := (.advance 8 10 t44573)
theorem t21836_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,0,0,5,3] [] [] t21836 = true := by
  dsimp only [t21836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44573_ok]
  decide +kernel
def t21835 : CertTree := (.advance 8 10 t44572)
theorem t21835_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,0,0,5,3] [] [] t21835 = true := by
  dsimp only [t21835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44572_ok]
  decide +kernel
def t21834 : CertTree := (.conflictDup 0 2 8 10)
theorem t21834_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,0,0,5,3] [] [] t21834 = true := by
  decide +kernel
def t21833 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t21833_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,0,5,3] [7] [] t21833 = true := by
  decide +kernel
def t21832 : CertTree := (.branch false t44567 [(1,t44568),(2,t44569),(5,t44570),(6,t44571)])
theorem t21832_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,5,7,3] [] [] t21832 = true := by
  dsimp only [t21832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44567_ok,t44568_ok,t44569_ok,t44570_ok,t44571_ok]
  decide +kernel
def t21831 : CertTree := (.branch false t44562 [(1,t44563),(2,t44564),(5,t44565),(8,t44566)])
theorem t21831_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,7,5,0,3] [] [] t21831 = true := by
  dsimp only [t21831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44562_ok,t44563_ok,t44564_ok,t44565_ok,t44566_ok]
  decide +kernel
def t21830 : CertTree := (.branch false t44557 [(1,t44558),(2,t44559),(6,t44560),(8,t44561)])
theorem t21830_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,0,5,0,3] [] [] t21830 = true := by
  dsimp only [t21830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44557_ok,t44558_ok,t44559_ok,t44560_ok,t44561_ok]
  decide +kernel
def t21829 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882)] [])
theorem t21829_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,0,5,0,3] [] [] t21829 = true := by
  decide +kernel
def t21828 : CertTree := (.advance 0 2 t44556)
theorem t21828_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,0,5,0,3] [] [] t21828 = true := by
  dsimp only [t21828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44556_ok]
  decide +kernel
def t21827 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t21827_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,0,5,0,3] [7] [] t21827 = true := by
  decide +kernel
def t21826 : CertTree := (.branch false t44551 [(1,t44552),(2,t44553),(5,t44554),(7,t44555)])
theorem t21826_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,5,0,7,3] [] [] t21826 = true := by
  dsimp only [t21826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44551_ok,t44552_ok,t44553_ok,t44554_ok,t44555_ok]
  decide +kernel
def t21825 : CertTree := (.branch false t44546 [(1,t44547),(2,t44548),(5,t44549),(8,t44550)])
theorem t21825_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,5,7,0,3] [] [] t21825 = true := by
  dsimp only [t21825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44546_ok,t44547_ok,t44548_ok,t44549_ok,t44550_ok]
  decide +kernel
def t21824 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t21824_ok : checkTreeNode 11 72 8 [1,0,0,2,4,7,5,0,0,3] [] [] t21824 = true := by
  decide +kernel
def t21823 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t21823_ok : checkTreeNode 11 72 8 [1,0,7,2,4,0,5,0,0,3] [] [] t21823 = true := by
  decide +kernel
def t21822 : CertTree := (.advance 0 2 t44545)
theorem t21822_ok : checkTreeNode 11 72 8 [1,7,0,2,4,0,5,0,0,3] [] [] t21822 = true := by
  dsimp only [t21822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44545_ok]
  decide +kernel
def t21821 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t21821_ok : checkTreeNode 11 72 8 [1,0,0,2,4,0,5,0,0,3] [7] [] t21821 = true := by
  decide +kernel
def t21820 : CertTree := (.dual 10005 [(417,p 0x55528e614728a39079a3082),(833,p 0x4c739c48a1082),(833,p 0x44739c48a1082),(1250,p 0x44739c38a1082)] [])
theorem t21820_ok : checkTreeNode 11 72 8 [1,0,0,2,4,5,0,0,7,3] [] [] t21820 = true := by
  decide +kernel
def t21819 : CertTree := (.branch false t44540 [(1,t44541),(2,t44542),(6,t44543),(8,t44544)])
theorem t21819_ok : checkTreeNode 11 72 8 [1,0,0,2,4,5,0,7,0,3] [] [] t21819 = true := by
  dsimp only [t21819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44540_ok,t44541_ok,t44542_ok,t44543_ok,t44544_ok]
  decide +kernel
def t21818 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t21818_ok : checkTreeNode 11 72 8 [1,0,0,2,4,5,7,0,0,3] [] [] t21818 = true := by
  decide +kernel
def t21817 : CertTree := (.conflictDup 2 4 4 6)
theorem t21817_ok : checkTreeNode 11 72 8 [1,0,7,2,4,5,0,0,0,3] [] [] t21817 = true := by
  decide +kernel
def t21816 : CertTree := (.dual 9997 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0xaa239ce),(833,p 0x264210),(833,p 0x4a52)] [])
theorem t21816_ok : checkTreeNode 11 72 8 [1,7,0,2,4,5,0,0,0,3] [] [] t21816 = true := by
  decide +kernel
def t21815 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t21815_ok : checkTreeNode 11 72 8 [1,0,0,2,4,5,0,0,0,3] [7] [] t21815 = true := by
  decide +kernel
def t8245 : CertTree := (.branch false t21833 [(1,t21834),(2,t21835),(5,t21836),(6,t21837),(7,t21838)])
theorem t8245_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,0,0,5,3] [] [] t8245 = true := by
  dsimp only [t8245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21833_ok,t21834_ok,t21835_ok,t21836_ok,t21837_ok,t21838_ok]
  decide +kernel
def t8244 : CertTree := (.branch false t21827 [(1,t21828),(2,t21829),(5,t21830),(6,t21831),(8,t21832)])
theorem t8244_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,0,5,0,3] [] [] t8244 = true := by
  dsimp only [t8244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21827_ok,t21828_ok,t21829_ok,t21830_ok,t21831_ok,t21832_ok]
  decide +kernel
def t8243 : CertTree := (.branch false t21821 [(1,t21822),(2,t21823),(5,t21824),(7,t21825),(8,t21826)])
theorem t8243_ok : checkTreeNode 11 72 7 [1,0,0,2,4,0,5,0,0,3] [] [] t8243 = true := by
  dsimp only [t8243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21821_ok,t21822_ok,t21823_ok,t21824_ok,t21825_ok,t21826_ok]
  decide +kernel
def t8242 : CertTree := (.branch false t21815 [(1,t21816),(2,t21817),(6,t21818),(7,t21819),(8,t21820)])
theorem t8242_ok : checkTreeNode 11 72 7 [1,0,0,2,4,5,0,0,0,3] [] [] t8242 = true := by
  dsimp only [t8242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21815_ok,t21816_ok,t21817_ok,t21818_ok,t21819_ok,t21820_ok]
  decide +kernel
def t2440 : CertTree := (.advance 3 5 t8245)
theorem t2440_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,0,5,3] [] [] t2440 = true := by
  dsimp only [t2440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8245_ok]
  decide +kernel
def t2439 : CertTree := (.advance 3 5 t8244)
theorem t2439_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,5,0,3] [] [] t2439 = true := by
  dsimp only [t2439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8244_ok]
  decide +kernel
def t2438 : CertTree := (.advance 3 5 t8243)
theorem t2438_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,5,0,0,3] [] [] t2438 = true := by
  dsimp only [t2438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8243_ok]
  decide +kernel
def t2437 : CertTree := (.advance 3 5 t8242)
theorem t2437_ok : checkTreeNode 11 72 6 [1,0,0,2,4,5,0,0,0,3] [] [] t2437 = true := by
  dsimp only [t2437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8242_ok]
  decide +kernel
def t2436 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t2436_ok : checkTreeNode 11 72 6 [1,0,5,2,4,0,0,0,0,3] [] [] t2436 = true := by
  decide +kernel
def t2435 : CertTree := (.conflictDup 0 2 3 5)
theorem t2435_ok : checkTreeNode 11 72 6 [1,5,0,2,4,0,0,0,0,3] [] [] t2435 = true := by
  decide +kernel
def t2434 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t2434_ok : checkTreeNode 11 72 6 [1,0,0,2,4,0,0,0,0,3] [5] [] t2434 = true := by
  decide +kernel
def t508 : CertTree := (.dual 8 [(1,p 0x5555553c7314398818c3162882),(1,p 0x2aaa239ce)] [])
theorem t508_ok : checkTreeNode 11 72 5 [1,0,3,4,2,0,0,0,0,0] [] [] t508 = true := by
  decide +kernel
def t507 : CertTree := (.dual 10 [(1,p 0x5555533c731468c41852082902),(4,p 0xaa689e318c),(1,p 0x5494a439ce),(2,p 0x5294)] [])
theorem t507_ok : checkTreeNode 11 72 5 [1,4,3,0,2,0,0,0,0,0] [] [] t507 = true := by
  decide +kernel
def t506 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f1883162882),(2,p 0xaaaaaa88e628d1483122082),(2,p 0x2aaaa79e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t506_ok : checkTreeNode 11 72 5 [1,0,3,0,2,0,0,0,0,0] [4] [] t506 = true := by
  decide +kernel
def t500 : CertTree := (.branch false t2434 [(1,t2435),(2,t2436),(5,t2437),(6,t2438),(7,t2439),(8,t2440)])
theorem t500_ok : checkTreeNode 11 72 5 [1,0,0,2,4,0,0,0,0,3] [] [] t500 = true := by
  dsimp only [t500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2434_ok,t2435_ok,t2436_ok,t2437_ok,t2438_ok,t2439_ok,t2440_ok]
  decide +kernel
end Pure11L72
