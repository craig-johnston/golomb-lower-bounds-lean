import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229778 : CertTree := (.conflictDup 4 6 7 10)
theorem t229778_ok : checkTreeNode 11 72 17 [5,2,13,10,1,16,4,8,6,3] [] [] t229778 = true := by
  decide +kernel
def t229777 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t229777_ok : checkTreeNode 11 72 17 [5,2,13,10,1,0,4,8,6,3] [16] [] t229777 = true := by
  decide +kernel
def t228368 : CertTree := (.branch false t229777 [(5,t229778)])
theorem t228368_ok : checkTreeNode 11 72 16 [5,2,13,10,1,0,4,8,6,3] [] [] t228368 = true := by
  dsimp only [t228368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229777_ok,t229778_ok]
  decide +kernel
def t228367 : CertTree := (.conflictDup 2 5 7 10)
theorem t228367_ok : checkTreeNode 11 72 16 [5,2,4,15,1,13,10,8,9,3] [] [] t228367 = true := by
  decide +kernel
def t228366 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228366_ok : checkTreeNode 11 72 16 [5,2,4,0,1,13,10,8,9,3] [15] [] t228366 = true := by
  decide +kernel
def t225534 : CertTree := (.advance 1 3 t228368)
theorem t225534_ok : checkTreeNode 11 72 15 [5,2,13,10,1,0,4,8,6,3] [] [] t225534 = true := by
  dsimp only [t225534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228368_ok]
  decide +kernel
def t225533 : CertTree := (.branch false t228366 [(3,t228367)])
theorem t225533_ok : checkTreeNode 11 72 15 [5,2,4,0,1,13,10,8,9,3] [] [] t225533 = true := by
  dsimp only [t225533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228366_ok,t228367_ok]
  decide +kernel
def t219710 : CertTree := (.conflictDup 5 7 7 10)
theorem t219710_ok : checkTreeNode 11 72 14 [5,2,0,10,1,13,4,8,6,3] [] [] t219710 = true := by
  decide +kernel
def t219709 : CertTree := (.advance 7 9 t225534)
theorem t219709_ok : checkTreeNode 11 72 14 [5,2,13,10,1,0,4,8,6,3] [] [] t219709 = true := by
  dsimp only [t219709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225534_ok]
  decide +kernel
def t219708 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219708_ok : checkTreeNode 11 72 14 [5,2,0,10,1,0,4,8,6,3] [13] [] t219708 = true := by
  decide +kernel
def t219707 : CertTree := (.conflictDup 0 3 5 7)
theorem t219707_ok : checkTreeNode 11 72 14 [6,2,9,0,1,4,13,12,7,3] [] [] t219707 = true := by
  decide +kernel
def t219706 : CertTree := (.conflictDup 2 4 7 10)
theorem t219706_ok : checkTreeNode 11 72 14 [6,2,9,13,1,4,0,12,7,3] [] [] t219706 = true := by
  decide +kernel
def t219705 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t219705_ok : checkTreeNode 11 72 14 [6,2,9,0,1,4,0,12,7,3] [13] [] t219705 = true := by
  decide +kernel
def t219704 : CertTree := (.advance 4 6 t225533)
theorem t219704_ok : checkTreeNode 11 72 14 [5,2,4,0,1,13,10,8,9,3] [] [] t219704 = true := by
  dsimp only [t219704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225533_ok]
  decide +kernel
def t219703 : CertTree := (.conflictDup 1 5 7 10)
theorem t219703_ok : checkTreeNode 11 72 14 [5,2,4,13,1,0,10,8,9,3] [] [] t219703 = true := by
  decide +kernel
def t219702 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219702_ok : checkTreeNode 11 72 14 [5,2,4,0,1,0,10,8,9,3] [13] [] t219702 = true := by
  decide +kernel
def t219701 : CertTree := (.conflictDup 4 7 7 10)
theorem t219701_ok : checkTreeNode 11 72 14 [5,2,4,0,1,13,8,10,9,3] [] [] t219701 = true := by
  decide +kernel
def t219700 : CertTree := (.conflictDup 1 4 7 9)
theorem t219700_ok : checkTreeNode 11 72 14 [5,2,4,13,1,0,8,10,9,3] [] [] t219700 = true := by
  decide +kernel
def t219699 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219699_ok : checkTreeNode 11 72 14 [5,2,4,0,1,0,8,10,9,3] [13] [] t219699 = true := by
  decide +kernel
def t206627 : CertTree := (.branch false t219708 [(2,t219709),(5,t219710)])
theorem t206627_ok : checkTreeNode 11 72 13 [5,2,0,10,1,0,4,8,6,3] [] [] t206627 = true := by
  dsimp only [t206627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219708_ok,t219709_ok,t219710_ok]
  decide +kernel
def t206626 : CertTree := (.branch false t219705 [(3,t219706),(6,t219707)])
theorem t206626_ok : checkTreeNode 11 72 13 [6,2,9,0,1,4,0,12,7,3] [] [] t206626 = true := by
  dsimp only [t206626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219705_ok,t219706_ok,t219707_ok]
  decide +kernel
def t206625 : CertTree := (.conflictDup 0 3 4 7)
theorem t206625_ok : checkTreeNode 11 72 13 [6,2,9,0,1,4,12,0,7,3] [] [] t206625 = true := by
  decide +kernel
def t206624 : CertTree := (.conflictDup 0 3 3 6)
theorem t206624_ok : checkTreeNode 11 72 13 [6,2,9,12,1,4,0,0,7,3] [] [] t206624 = true := by
  decide +kernel
def t206623 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t206623_ok : checkTreeNode 11 72 13 [6,2,9,0,1,4,0,0,7,3] [12] [] t206623 = true := by
  decide +kernel
def t206622 : CertTree := (.branch false t219702 [(3,t219703),(5,t219704)])
theorem t206622_ok : checkTreeNode 11 72 13 [5,2,4,0,1,0,10,8,9,3] [] [] t206622 = true := by
  dsimp only [t206622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219702_ok,t219703_ok,t219704_ok]
  decide +kernel
def t206621 : CertTree := (.conflictDup 4 6 8 10)
theorem t206621_ok : checkTreeNode 11 72 13 [5,2,4,0,1,12,9,8,10,3] [] [] t206621 = true := by
  decide +kernel
def t206620 : CertTree := (.conflictDup 3 5 8 10)
theorem t206620_ok : checkTreeNode 11 72 13 [5,2,4,12,1,0,9,8,10,3] [] [] t206620 = true := by
  decide +kernel
def t206619 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206619_ok : checkTreeNode 11 72 13 [5,2,4,0,1,0,9,8,10,3] [12] [] t206619 = true := by
  decide +kernel
def t206618 : CertTree := (.branch false t219699 [(3,t219700),(5,t219701)])
theorem t206618_ok : checkTreeNode 11 72 13 [5,2,4,0,1,0,8,10,9,3] [] [] t206618 = true := by
  dsimp only [t206618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219699_ok,t219700_ok,t219701_ok]
  decide +kernel
def t206617 : CertTree := (.conflictDup 4 6 8 10)
theorem t206617_ok : checkTreeNode 11 72 13 [5,2,4,0,1,12,8,9,10,3] [] [] t206617 = true := by
  decide +kernel
def t206616 : CertTree := (.conflictDup 3 5 8 10)
theorem t206616_ok : checkTreeNode 11 72 13 [5,2,4,12,1,0,8,9,10,3] [] [] t206616 = true := by
  decide +kernel
def t206615 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206615_ok : checkTreeNode 11 72 13 [5,2,4,0,1,0,8,9,10,3] [12] [] t206615 = true := by
  decide +kernel
def t181979 : CertTree := (.conflictDup 0 3 6 8)
theorem t181979_ok : checkTreeNode 11 72 12 [8,2,5,0,1,0,4,11,6,3] [] [] t181979 = true := by
  decide +kernel
def t181978 : CertTree := (.conflictDup 0 3 5 7)
theorem t181978_ok : checkTreeNode 11 72 12 [8,2,5,0,1,11,4,0,6,3] [] [] t181978 = true := by
  decide +kernel
def t181977 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t181977_ok : checkTreeNode 11 72 12 [8,2,5,11,1,0,4,0,6,3] [] [] t181977 = true := by
  decide +kernel
def t181976 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t181976_ok : checkTreeNode 11 72 12 [8,2,5,0,1,0,4,0,6,3] [11] [] t181976 = true := by
  decide +kernel
def t181975 : CertTree := (.conflictDup 4 6 8 10)
theorem t181975_ok : checkTreeNode 11 72 12 [6,2,5,0,1,11,4,10,9,3] [] [] t181975 = true := by
  decide +kernel
def t181974 : CertTree := (.conflictDup 3 5 8 10)
theorem t181974_ok : checkTreeNode 11 72 12 [6,2,5,11,1,0,4,10,9,3] [] [] t181974 = true := by
  decide +kernel
def t181973 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t181973_ok : checkTreeNode 11 72 12 [6,2,5,0,1,0,4,10,9,3] [11] [] t181973 = true := by
  decide +kernel
def t181972 : CertTree := (.advance 6 8 t206627)
theorem t181972_ok : checkTreeNode 11 72 12 [5,2,0,10,1,0,4,8,6,3] [] [] t181972 = true := by
  dsimp only [t181972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206627_ok]
  decide +kernel
def t181971 : CertTree := (.conflictDup 0 3 6 8)
theorem t181971_ok : checkTreeNode 11 72 12 [5,2,8,0,1,0,4,11,6,3] [] [] t181971 = true := by
  decide +kernel
def t181970 : CertTree := (.conflictDup 0 3 5 7)
theorem t181970_ok : checkTreeNode 11 72 12 [5,2,8,0,1,11,4,0,6,3] [] [] t181970 = true := by
  decide +kernel
def t181969 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t181969_ok : checkTreeNode 11 72 12 [5,2,8,11,1,0,4,0,6,3] [] [] t181969 = true := by
  decide +kernel
def t181968 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t181968_ok : checkTreeNode 11 72 12 [5,2,8,0,1,0,4,0,6,3] [11] [] t181968 = true := by
  decide +kernel
def t181967 : CertTree := (.conflictDup 4 6 8 10)
theorem t181967_ok : checkTreeNode 11 72 12 [5,2,6,0,1,11,4,10,9,3] [] [] t181967 = true := by
  decide +kernel
def t181966 : CertTree := (.conflictDup 3 5 8 10)
theorem t181966_ok : checkTreeNode 11 72 12 [5,2,6,11,1,0,4,10,9,3] [] [] t181966 = true := by
  decide +kernel
def t181965 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t181965_ok : checkTreeNode 11 72 12 [5,2,6,0,1,0,4,10,9,3] [11] [] t181965 = true := by
  decide +kernel
def t181964 : CertTree := (.conflictDup 4 7 7 9)
theorem t181964_ok : checkTreeNode 11 72 12 [6,2,0,0,1,4,11,9,7,3] [] [] t181964 = true := by
  decide +kernel
def t181963 : CertTree := (.conflictDup 3 6 7 9)
theorem t181963_ok : checkTreeNode 11 72 12 [6,2,0,11,1,4,0,9,7,3] [] [] t181963 = true := by
  decide +kernel
def t181962 : CertTree := (.conflictDup 0 3 7 10)
theorem t181962_ok : checkTreeNode 11 72 12 [6,2,11,0,1,4,0,9,7,3] [] [] t181962 = true := by
  decide +kernel
def t181961 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181961_ok : checkTreeNode 11 72 12 [6,2,0,0,1,4,0,9,7,3] [11] [] t181961 = true := by
  decide +kernel
def t181960 : CertTree := (.branch false t206623 [(3,t206624),(6,t206625),(7,t206626)])
theorem t181960_ok : checkTreeNode 11 72 12 [6,2,9,0,1,4,0,0,7,3] [] [] t181960 = true := by
  dsimp only [t181960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206623_ok,t206624_ok,t206625_ok,t206626_ok]
  decide +kernel
def t181959 : CertTree := (.advance 8 10 t206622)
theorem t181959_ok : checkTreeNode 11 72 12 [5,2,4,0,1,0,10,8,9,3] [] [] t181959 = true := by
  dsimp only [t181959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206622_ok]
  decide +kernel
def t181958 : CertTree := (.branch false t206619 [(3,t206620),(5,t206621)])
theorem t181958_ok : checkTreeNode 11 72 12 [5,2,4,0,1,0,9,8,10,3] [] [] t181958 = true := by
  dsimp only [t181958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206619_ok,t206620_ok,t206621_ok]
  decide +kernel
def t181957 : CertTree := (.advance 8 10 t206618)
theorem t181957_ok : checkTreeNode 11 72 12 [5,2,4,0,1,0,8,10,9,3] [] [] t181957 = true := by
  dsimp only [t181957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206618_ok]
  decide +kernel
def t181956 : CertTree := (.branch false t206615 [(3,t206616),(5,t206617)])
theorem t181956_ok : checkTreeNode 11 72 12 [5,2,4,0,1,0,8,9,10,3] [] [] t181956 = true := by
  dsimp only [t181956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206615_ok,t206616_ok,t206617_ok]
  decide +kernel
def t148660 : CertTree := (.branch false t181976 [(3,t181977),(5,t181978),(7,t181979)])
theorem t148660_ok : checkTreeNode 11 72 11 [8,2,5,0,1,0,4,0,6,3] [] [] t148660 = true := by
  dsimp only [t148660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181976_ok,t181977_ok,t181978_ok,t181979_ok]
  decide +kernel
def t148659 : CertTree := (.branch false t181973 [(3,t181974),(5,t181975)])
theorem t148659_ok : checkTreeNode 11 72 11 [6,2,5,0,1,0,4,10,9,3] [] [] t148659 = true := by
  dsimp only [t148659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181973_ok,t181974_ok,t181975_ok]
  decide +kernel
def t148658 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t148658_ok : checkTreeNode 11 72 11 [6,2,5,0,1,10,4,0,9,3] [] [] t148658 = true := by
  decide +kernel
def t148657 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t148657_ok : checkTreeNode 11 72 11 [6,2,5,10,1,0,4,0,9,3] [] [] t148657 = true := by
  decide +kernel
def t148656 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148656_ok : checkTreeNode 11 72 11 [6,2,5,0,1,0,4,0,9,3] [10] [] t148656 = true := by
  decide +kernel
def t148655 : CertTree := (.conflictDup 5 7 7 9)
theorem t148655_ok : checkTreeNode 11 72 11 [5,2,0,0,1,10,4,8,6,3] [] [] t148655 = true := by
  decide +kernel
def t148654 : CertTree := (.advance 3 5 t181972)
theorem t148654_ok : checkTreeNode 11 72 11 [5,2,0,10,1,0,4,8,6,3] [] [] t148654 = true := by
  dsimp only [t148654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181972_ok]
  decide +kernel
def t148653 : CertTree := (.conflictDup 0 3 7 10)
theorem t148653_ok : checkTreeNode 11 72 11 [5,2,10,0,1,0,4,8,6,3] [] [] t148653 = true := by
  decide +kernel
def t148652 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148652_ok : checkTreeNode 11 72 11 [5,2,0,0,1,0,4,8,6,3] [10] [] t148652 = true := by
  decide +kernel
def t148651 : CertTree := (.branch false t181968 [(3,t181969),(5,t181970),(7,t181971)])
theorem t148651_ok : checkTreeNode 11 72 11 [5,2,8,0,1,0,4,0,6,3] [] [] t148651 = true := by
  dsimp only [t148651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181968_ok,t181969_ok,t181970_ok,t181971_ok]
  decide +kernel
def t148650 : CertTree := (.branch false t181965 [(3,t181966),(5,t181967)])
theorem t148650_ok : checkTreeNode 11 72 11 [5,2,6,0,1,0,4,10,9,3] [] [] t148650 = true := by
  dsimp only [t148650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181965_ok,t181966_ok,t181967_ok]
  decide +kernel
def t148649 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t148649_ok : checkTreeNode 11 72 11 [5,2,6,0,1,10,4,0,9,3] [] [] t148649 = true := by
  decide +kernel
def t148648 : CertTree := (.dual 10003 [(556,p 0x2a520e4483143988),(1111,p 0x1525071e398a)] [])
theorem t148648_ok : checkTreeNode 11 72 11 [5,2,6,10,1,0,4,0,9,3] [] [] t148648 = true := by
  decide +kernel
def t148647 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148647_ok : checkTreeNode 11 72 11 [5,2,6,0,1,0,4,0,9,3] [10] [] t148647 = true := by
  decide +kernel
def t148646 : CertTree := (.branch false t181961 [(2,t181962),(3,t181963),(6,t181964)])
theorem t148646_ok : checkTreeNode 11 72 11 [6,2,0,0,1,4,0,9,7,3] [] [] t148646 = true := by
  dsimp only [t148646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181961_ok,t181962_ok,t181963_ok,t181964_ok]
  decide +kernel
def t148645 : CertTree := (.advance 1 3 t181960)
theorem t148645_ok : checkTreeNode 11 72 11 [6,2,9,0,1,4,0,0,7,3] [] [] t148645 = true := by
  dsimp only [t148645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181960_ok]
  decide +kernel
def t148644 : CertTree := (.dual 9997 [(571,p 0xf34618830c2),(858,p 0xd1c318818c2),(285,p 0xe18c4)] [])
theorem t148644_ok : checkTreeNode 11 72 11 [6,2,0,0,1,4,10,7,9,3] [] [] t148644 = true := by
  decide +kernel
def t148643 : CertTree := (.dual 10005 [(667,p 0xa94730a39441c83c618830c2),(1333,p 0x18c6)] [])
theorem t148643_ok : checkTreeNode 11 72 11 [6,2,0,10,1,4,0,7,9,3] [] [] t148643 = true := by
  decide +kernel
def t148642 : CertTree := (.conflictDup 1 3 8 10)
theorem t148642_ok : checkTreeNode 11 72 11 [6,2,10,0,1,4,0,7,9,3] [] [] t148642 = true := by
  decide +kernel
def t148641 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148641_ok : checkTreeNode 11 72 11 [6,2,0,0,1,4,0,7,9,3] [10] [] t148641 = true := by
  decide +kernel
def t148640 : CertTree := (.dual 6 [(1,p 0x22418a2c520c2904)] [])
theorem t148640_ok : checkTreeNode 11 72 11 [7,2,4,0,1,0,5,10,8,3] [] [] t148640 = true := by
  decide +kernel
def t148639 : CertTree := (.conflictDup 4 6 8 10)
theorem t148639_ok : checkTreeNode 11 72 11 [7,2,4,0,1,10,5,0,8,3] [] [] t148639 = true := by
  decide +kernel
def t148638 : CertTree := (.conflictDup 3 5 8 10)
theorem t148638_ok : checkTreeNode 11 72 11 [7,2,4,10,1,0,5,0,8,3] [] [] t148638 = true := by
  decide +kernel
def t148637 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148637_ok : checkTreeNode 11 72 11 [7,2,4,0,1,0,5,0,8,3] [10] [] t148637 = true := by
  decide +kernel
def t148636 : CertTree := (.advance 0 3 t181959)
theorem t148636_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,10,8,9,3] [] [] t148636 = true := by
  dsimp only [t148636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181959_ok]
  decide +kernel
def t148635 : CertTree := (.conflictDup 0 3 4 6)
theorem t148635_ok : checkTreeNode 11 72 11 [5,2,4,0,1,10,0,8,9,3] [] [] t148635 = true := by
  decide +kernel
def t148634 : CertTree := (.conflictDup 1 5 7 9)
theorem t148634_ok : checkTreeNode 11 72 11 [5,2,4,10,1,0,0,8,9,3] [] [] t148634 = true := by
  decide +kernel
def t148633 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t148633_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,0,8,9,3] [10] [] t148633 = true := by
  decide +kernel
def t148632 : CertTree := (.advance 0 3 t181958)
theorem t148632_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,9,8,10,3] [] [] t148632 = true := by
  dsimp only [t148632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181958_ok]
  decide +kernel
def t148631 : CertTree := (.conflictDup 0 3 4 6)
theorem t148631_ok : checkTreeNode 11 72 11 [5,2,4,0,1,10,9,8,0,3] [] [] t148631 = true := by
  decide +kernel
def t148630 : CertTree := (.conflictDup 1 5 6 8)
theorem t148630_ok : checkTreeNode 11 72 11 [5,2,4,10,1,0,9,8,0,3] [] [] t148630 = true := by
  decide +kernel
def t148629 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148629_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,9,8,0,3] [10] [] t148629 = true := by
  decide +kernel
def t148628 : CertTree := (.advance 0 3 t181957)
theorem t148628_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,8,10,9,3] [] [] t148628 = true := by
  dsimp only [t148628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181957_ok]
  decide +kernel
def t148627 : CertTree := (.conflictDup 0 3 4 6)
theorem t148627_ok : checkTreeNode 11 72 11 [5,2,4,0,1,10,8,0,9,3] [] [] t148627 = true := by
  decide +kernel
def t148626 : CertTree := (.conflictDup 0 3 3 5)
theorem t148626_ok : checkTreeNode 11 72 11 [5,2,4,10,1,0,8,0,9,3] [] [] t148626 = true := by
  decide +kernel
def t148625 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148625_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,8,0,9,3] [10] [] t148625 = true := by
  decide +kernel
def t148624 : CertTree := (.advance 0 3 t181956)
theorem t148624_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,8,9,10,3] [] [] t148624 = true := by
  dsimp only [t148624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181956_ok]
  decide +kernel
def t148623 : CertTree := (.conflictDup 0 3 4 6)
theorem t148623_ok : checkTreeNode 11 72 11 [5,2,4,0,1,10,8,9,0,3] [] [] t148623 = true := by
  decide +kernel
def t148622 : CertTree := (.conflictDup 1 5 6 8)
theorem t148622_ok : checkTreeNode 11 72 11 [5,2,4,10,1,0,8,9,0,3] [] [] t148622 = true := by
  decide +kernel
def t148621 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148621_ok : checkTreeNode 11 72 11 [5,2,4,0,1,0,8,9,0,3] [10] [] t148621 = true := by
  decide +kernel
def t109309 : CertTree := (.advance 0 2 t148660)
theorem t109309_ok : checkTreeNode 11 72 10 [8,2,5,0,1,0,4,0,6,3] [] [] t109309 = true := by
  dsimp only [t109309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148660_ok]
  decide +kernel
def t109308 : CertTree := (.branch false t148656 [(3,t148657),(5,t148658),(7,t148659)])
theorem t109308_ok : checkTreeNode 11 72 10 [6,2,5,0,1,0,4,0,9,3] [] [] t109308 = true := by
  dsimp only [t109308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148656_ok,t148657_ok,t148658_ok,t148659_ok]
  decide +kernel
def t109307 : CertTree := (.conflictDup 0 3 6 8)
theorem t109307_ok : checkTreeNode 11 72 10 [6,2,5,0,1,0,4,9,0,3] [] [] t109307 = true := by
  decide +kernel
def t109306 : CertTree := (.conflictDup 0 3 5 7)
theorem t109306_ok : checkTreeNode 11 72 10 [6,2,5,0,1,9,4,0,0,3] [] [] t109306 = true := by
  decide +kernel
def t109305 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t109305_ok : checkTreeNode 11 72 10 [6,2,5,9,1,0,4,0,0,3] [] [] t109305 = true := by
  decide +kernel
def t109304 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t109304_ok : checkTreeNode 11 72 10 [6,2,5,0,1,0,4,0,0,3] [9] [] t109304 = true := by
  decide +kernel
def t109303 : CertTree := (.branch false t148652 [(2,t148653),(3,t148654),(5,t148655)])
theorem t109303_ok : checkTreeNode 11 72 10 [5,2,0,0,1,0,4,8,6,3] [] [] t109303 = true := by
  dsimp only [t109303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148652_ok,t148653_ok,t148654_ok,t148655_ok]
  decide +kernel
def t109302 : CertTree := (.advance 1 3 t148651)
theorem t109302_ok : checkTreeNode 11 72 10 [5,2,8,0,1,0,4,0,6,3] [] [] t109302 = true := by
  dsimp only [t109302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148651_ok]
  decide +kernel
def t109301 : CertTree := (.conflictDup 4 7 7 9)
theorem t109301_ok : checkTreeNode 11 72 10 [5,2,0,0,1,9,4,6,8,3] [] [] t109301 = true := by
  decide +kernel
def t109300 : CertTree := (.conflictDup 3 5 6 8)
theorem t109300_ok : checkTreeNode 11 72 10 [5,2,0,9,1,0,4,6,8,3] [] [] t109300 = true := by
  decide +kernel
def t109299 : CertTree := (.conflictDup 1 3 8 10)
theorem t109299_ok : checkTreeNode 11 72 10 [5,2,9,0,1,0,4,6,8,3] [] [] t109299 = true := by
  decide +kernel
def t109298 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109298_ok : checkTreeNode 11 72 10 [5,2,0,0,1,0,4,6,8,3] [9] [] t109298 = true := by
  decide +kernel
def t109297 : CertTree := (.branch false t148647 [(3,t148648),(5,t148649),(7,t148650)])
theorem t109297_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,4,0,9,3] [] [] t109297 = true := by
  dsimp only [t109297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148647_ok,t148648_ok,t148649_ok,t148650_ok]
  decide +kernel
def t109296 : CertTree := (.conflictDup 0 3 6 8)
theorem t109296_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,4,9,0,3] [] [] t109296 = true := by
  decide +kernel
def t109295 : CertTree := (.conflictDup 0 3 5 7)
theorem t109295_ok : checkTreeNode 11 72 10 [5,2,6,0,1,9,4,0,0,3] [] [] t109295 = true := by
  decide +kernel
def t109294 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t109294_ok : checkTreeNode 11 72 10 [5,2,6,9,1,0,4,0,0,3] [] [] t109294 = true := by
  decide +kernel
def t109293 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t109293_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,4,0,0,3] [9] [] t109293 = true := by
  decide +kernel
def t109292 : CertTree := (.advance 8 10 t148646)
theorem t109292_ok : checkTreeNode 11 72 10 [6,2,0,0,1,4,0,9,7,3] [] [] t109292 = true := by
  dsimp only [t109292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148646_ok]
  decide +kernel
def t109291 : CertTree := (.dual 2 [(1,p 0x842058e18c4),(1,p 0x4210)] [])
theorem t109291_ok : checkTreeNode 11 72 10 [6,2,0,0,1,4,9,0,7,3] [] [] t109291 = true := by
  decide +kernel
def t109290 : CertTree := (.conflictDup 3 5 8 10)
theorem t109290_ok : checkTreeNode 11 72 10 [6,2,0,9,1,4,0,0,7,3] [] [] t109290 = true := by
  decide +kernel
def t109289 : CertTree := (.advance 8 10 t148645)
theorem t109289_ok : checkTreeNode 11 72 10 [6,2,9,0,1,4,0,0,7,3] [] [] t109289 = true := by
  dsimp only [t109289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148645_ok]
  decide +kernel
def t109288 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109288_ok : checkTreeNode 11 72 10 [6,2,0,0,1,4,0,0,7,3] [9] [] t109288 = true := by
  decide +kernel
def t109287 : CertTree := (.branch false t148641 [(2,t148642),(3,t148643),(6,t148644)])
theorem t109287_ok : checkTreeNode 11 72 10 [6,2,0,0,1,4,0,7,9,3] [] [] t109287 = true := by
  dsimp only [t109287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148641_ok,t148642_ok,t148643_ok,t148644_ok]
  decide +kernel
def t109286 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t109286_ok : checkTreeNode 11 72 10 [6,2,0,0,1,4,9,7,0,3] [] [] t109286 = true := by
  decide +kernel
def t109285 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t109285_ok : checkTreeNode 11 72 10 [6,2,0,9,1,4,0,7,0,3] [] [] t109285 = true := by
  decide +kernel
def t109284 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t109284_ok : checkTreeNode 11 72 10 [6,2,9,0,1,4,0,7,0,3] [] [] t109284 = true := by
  decide +kernel
def t109283 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t109283_ok : checkTreeNode 11 72 10 [6,2,0,0,1,4,0,7,0,3] [9] [] t109283 = true := by
  decide +kernel
def t109282 : CertTree := (.branch false t148637 [(3,t148638),(5,t148639),(7,t148640)])
theorem t109282_ok : checkTreeNode 11 72 10 [7,2,4,0,1,0,5,0,8,3] [] [] t109282 = true := by
  dsimp only [t109282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148637_ok,t148638_ok,t148639_ok,t148640_ok]
  decide +kernel
def t109281 : CertTree := (.branch false t148633 [(3,t148634),(5,t148635),(6,t148636)])
theorem t109281_ok : checkTreeNode 11 72 10 [5,2,4,0,1,0,0,8,9,3] [] [] t109281 = true := by
  dsimp only [t109281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148633_ok,t148634_ok,t148635_ok,t148636_ok]
  decide +kernel
def t109280 : CertTree := (.branch false t148629 [(3,t148630),(5,t148631),(8,t148632)])
theorem t109280_ok : checkTreeNode 11 72 10 [5,2,4,0,1,0,9,8,0,3] [] [] t109280 = true := by
  dsimp only [t109280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148629_ok,t148630_ok,t148631_ok,t148632_ok]
  decide +kernel
def t109279 : CertTree := (.dual 9999 [(833,p 0x54a4a0990730839468c41852082902),(1667,p 0x14948739c2108),(2500,p 0x94a439ce)] [])
theorem t109279_ok : checkTreeNode 11 72 10 [5,2,4,0,1,9,0,8,0,3] [] [] t109279 = true := by
  decide +kernel
def t109278 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109278_ok : checkTreeNode 11 72 10 [5,2,4,9,1,0,0,8,0,3] [] [] t109278 = true := by
  decide +kernel
def t109277 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t109277_ok : checkTreeNode 11 72 10 [5,2,4,0,1,0,0,8,0,3] [9] [] t109277 = true := by
  decide +kernel
def t109276 : CertTree := (.branch false t148625 [(3,t148626),(5,t148627),(7,t148628)])
theorem t109276_ok : checkTreeNode 11 72 10 [5,2,4,0,1,0,8,0,9,3] [] [] t109276 = true := by
  dsimp only [t109276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148625_ok,t148626_ok,t148627_ok,t148628_ok]
  decide +kernel
def t109275 : CertTree := (.branch false t148621 [(3,t148622),(5,t148623),(8,t148624)])
theorem t109275_ok : checkTreeNode 11 72 10 [5,2,4,0,1,0,8,9,0,3] [] [] t109275 = true := by
  dsimp only [t109275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148621_ok,t148622_ok,t148623_ok,t148624_ok]
  decide +kernel
def t109274 : CertTree := (.dual 9998 [(833,p 0x555290710830841478c41862082902),(2500,p 0x2a4210)] [])
theorem t109274_ok : checkTreeNode 11 72 10 [5,2,4,0,1,9,8,0,0,3] [] [] t109274 = true := by
  decide +kernel
def t109273 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t109273_ok : checkTreeNode 11 72 10 [5,2,4,9,1,0,8,0,0,3] [] [] t109273 = true := by
  decide +kernel
def t109272 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t109272_ok : checkTreeNode 11 72 10 [5,2,4,0,1,0,8,0,0,3] [9] [] t109272 = true := by
  decide +kernel
def t69686 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t69686_ok : checkTreeNode 11 72 9 [0,2,5,0,1,0,4,8,6,3] [] [] t69686 = true := by
  decide +kernel
def t69685 : CertTree := (.conflictDup 4 6 8 10)
theorem t69685_ok : checkTreeNode 11 72 9 [0,2,5,0,1,8,4,0,6,3] [] [] t69685 = true := by
  decide +kernel
def t69684 : CertTree := (.conflictDup 3 5 8 10)
theorem t69684_ok : checkTreeNode 11 72 9 [0,2,5,8,1,0,4,0,6,3] [] [] t69684 = true := by
  decide +kernel
def t69683 : CertTree := (.advance 8 10 t109309)
theorem t69683_ok : checkTreeNode 11 72 9 [8,2,5,0,1,0,4,0,6,3] [] [] t69683 = true := by
  dsimp only [t69683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109309_ok]
  decide +kernel
def t69682 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t69682_ok : checkTreeNode 11 72 9 [0,2,5,0,1,0,4,0,6,3] [8] [] t69682 = true := by
  decide +kernel
def t69681 : CertTree := (.branch false t109304 [(3,t109305),(5,t109306),(7,t109307),(8,t109308)])
theorem t69681_ok : checkTreeNode 11 72 9 [6,2,5,0,1,0,4,0,0,3] [] [] t69681 = true := by
  dsimp only [t69681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109304_ok,t109305_ok,t109306_ok,t109307_ok,t109308_ok]
  decide +kernel
def t69680 : CertTree := (.advance 8 10 t109303)
theorem t69680_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,4,8,6,3] [] [] t69680 = true := by
  dsimp only [t69680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109303_ok]
  decide +kernel
def t69679 : CertTree := (.conflictDup 4 6 8 10)
theorem t69679_ok : checkTreeNode 11 72 9 [5,2,0,0,1,8,4,0,6,3] [] [] t69679 = true := by
  decide +kernel
def t69678 : CertTree := (.conflictDup 3 5 8 10)
theorem t69678_ok : checkTreeNode 11 72 9 [5,2,0,8,1,0,4,0,6,3] [] [] t69678 = true := by
  decide +kernel
def t69677 : CertTree := (.advance 8 10 t109302)
theorem t69677_ok : checkTreeNode 11 72 9 [5,2,8,0,1,0,4,0,6,3] [] [] t69677 = true := by
  dsimp only [t69677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109302_ok]
  decide +kernel
def t69676 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69676_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,4,0,6,3] [8] [] t69676 = true := by
  decide +kernel
def t69675 : CertTree := (.branch false t109298 [(2,t109299),(3,t109300),(5,t109301)])
theorem t69675_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,4,6,8,3] [] [] t69675 = true := by
  dsimp only [t69675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109298_ok,t109299_ok,t109300_ok,t109301_ok]
  decide +kernel
def t69674 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t69674_ok : checkTreeNode 11 72 9 [5,2,0,0,1,8,4,6,0,3] [] [] t69674 = true := by
  decide +kernel
def t69673 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69673_ok : checkTreeNode 11 72 9 [5,2,0,8,1,0,4,6,0,3] [] [] t69673 = true := by
  decide +kernel
def t69672 : CertTree := (.conflictDup 1 3 6 8)
theorem t69672_ok : checkTreeNode 11 72 9 [5,2,8,0,1,0,4,6,0,3] [] [] t69672 = true := by
  decide +kernel
def t69671 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69671_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,4,6,0,3] [8] [] t69671 = true := by
  decide +kernel
def t69670 : CertTree := (.branch false t109293 [(3,t109294),(5,t109295),(7,t109296),(8,t109297)])
theorem t69670_ok : checkTreeNode 11 72 9 [5,2,6,0,1,0,4,0,0,3] [] [] t69670 = true := by
  dsimp only [t69670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109293_ok,t109294_ok,t109295_ok,t109296_ok,t109297_ok]
  decide +kernel
def t69669 : CertTree := (.branch false t109288 [(2,t109289),(3,t109290),(6,t109291),(7,t109292)])
theorem t69669_ok : checkTreeNode 11 72 9 [6,2,0,0,1,4,0,0,7,3] [] [] t69669 = true := by
  dsimp only [t69669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109288_ok,t109289_ok,t109290_ok,t109291_ok,t109292_ok]
  decide +kernel
def t69668 : CertTree := (.branch false t109283 [(2,t109284),(3,t109285),(6,t109286),(8,t109287)])
theorem t69668_ok : checkTreeNode 11 72 9 [6,2,0,0,1,4,0,7,0,3] [] [] t69668 = true := by
  dsimp only [t69668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109283_ok,t109284_ok,t109285_ok,t109286_ok,t109287_ok]
  decide +kernel
def t69667 : CertTree := (.conflictDup 0 3 7 9)
theorem t69667_ok : checkTreeNode 11 72 9 [7,2,4,0,1,0,0,5,8,3] [] [] t69667 = true := by
  decide +kernel
def t69666 : CertTree := (.conflictDup 0 3 6 8)
theorem t69666_ok : checkTreeNode 11 72 9 [7,2,4,0,1,0,8,5,0,3] [] [] t69666 = true := by
  decide +kernel
def t69665 : CertTree := (.conflictDup 0 2 4 6)
theorem t69665_ok : checkTreeNode 11 72 9 [7,2,4,0,1,8,0,5,0,3] [] [] t69665 = true := by
  decide +kernel
def t69664 : CertTree := (.conflictDup 0 2 3 5)
theorem t69664_ok : checkTreeNode 11 72 9 [7,2,4,8,1,0,0,5,0,3] [] [] t69664 = true := by
  decide +kernel
def t69663 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69663_ok : checkTreeNode 11 72 9 [7,2,4,0,1,0,0,5,0,3] [8] [] t69663 = true := by
  decide +kernel
def t69662 : CertTree := (.dual 10002 [(1667,p 0x78e628b14830a4107),(3333,p 0xc6303)] [])
theorem t69662_ok : checkTreeNode 11 72 9 [0,2,4,0,1,0,5,8,7,3] [] [] t69662 = true := by
  decide +kernel
def t69661 : CertTree := (.dual 10002 [(1667,p 0xa94838b14830a4107),(3333,p 0x3)] [])
theorem t69661_ok : checkTreeNode 11 72 9 [0,2,4,0,1,8,5,0,7,3] [] [] t69661 = true := by
  decide +kernel
def t69660 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t69660_ok : checkTreeNode 11 72 9 [0,2,4,8,1,0,5,0,7,3] [] [] t69660 = true := by
  decide +kernel
def t69659 : CertTree := (.conflictDup 0 2 8 10)
theorem t69659_ok : checkTreeNode 11 72 9 [8,2,4,0,1,0,5,0,7,3] [] [] t69659 = true := by
  decide +kernel
def t69658 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t69658_ok : checkTreeNode 11 72 9 [0,2,4,0,1,0,5,0,7,3] [8] [] t69658 = true := by
  decide +kernel
def t69657 : CertTree := (.advance 0 2 t109282)
theorem t69657_ok : checkTreeNode 11 72 9 [7,2,4,0,1,0,5,0,8,3] [] [] t69657 = true := by
  dsimp only [t69657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109282_ok]
  decide +kernel
def t69656 : CertTree := (.conflictDup 0 3 6 8)
theorem t69656_ok : checkTreeNode 11 72 9 [7,2,4,0,1,0,5,8,0,3] [] [] t69656 = true := by
  decide +kernel
def t69655 : CertTree := (.conflictDup 0 3 5 7)
theorem t69655_ok : checkTreeNode 11 72 9 [7,2,4,0,1,8,5,0,0,3] [] [] t69655 = true := by
  decide +kernel
def t69654 : CertTree := (.conflictDup 0 2 3 5)
theorem t69654_ok : checkTreeNode 11 72 9 [7,2,4,8,1,0,5,0,0,3] [] [] t69654 = true := by
  decide +kernel
def t69653 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69653_ok : checkTreeNode 11 72 9 [7,2,4,0,1,0,5,0,0,3] [8] [] t69653 = true := by
  decide +kernel
def t69652 : CertTree := (.conflictDup 0 3 8 10)
theorem t69652_ok : checkTreeNode 11 72 9 [5,2,4,0,1,0,0,0,8,3] [] [] t69652 = true := by
  decide +kernel
def t69651 : CertTree := (.branch false t109277 [(3,t109278),(5,t109279),(6,t109280),(8,t109281)])
theorem t69651_ok : checkTreeNode 11 72 9 [5,2,4,0,1,0,0,8,0,3] [] [] t69651 = true := by
  dsimp only [t69651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109277_ok,t109278_ok,t109279_ok,t109280_ok,t109281_ok]
  decide +kernel
def t69650 : CertTree := (.branch false t109272 [(3,t109273),(5,t109274),(7,t109275),(8,t109276)])
theorem t69650_ok : checkTreeNode 11 72 9 [5,2,4,0,1,0,8,0,0,3] [] [] t69650 = true := by
  dsimp only [t69650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109272_ok,t109273_ok,t109274_ok,t109275_ok,t109276_ok]
  decide +kernel
def t69649 : CertTree := (.dual 10000 [(909,p 0xaaaa90730839468c41862082902),(2273,p 0xaa239ce)] [])
theorem t69649_ok : checkTreeNode 11 72 9 [5,2,4,0,1,8,0,0,0,3] [] [] t69649 = true := by
  decide +kernel
def t69648 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t69648_ok : checkTreeNode 11 72 9 [5,2,4,8,1,0,0,0,0,3] [] [] t69648 = true := by
  decide +kernel
def t69647 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69647_ok : checkTreeNode 11 72 9 [5,2,4,0,1,0,0,0,0,3] [8] [] t69647 = true := by
  decide +kernel
def t37759 : CertTree := (.branch false t69682 [(0,t69683),(3,t69684),(5,t69685),(7,t69686)])
theorem t37759_ok : checkTreeNode 11 72 8 [0,2,5,0,1,0,4,0,6,3] [] [] t37759 = true := by
  dsimp only [t37759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69682_ok,t69683_ok,t69684_ok,t69685_ok,t69686_ok]
  decide +kernel
def t37758 : CertTree := (.advance 0 2 t69681)
theorem t37758_ok : checkTreeNode 11 72 8 [6,2,5,0,1,0,4,0,0,3] [] [] t37758 = true := by
  dsimp only [t37758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69681_ok]
  decide +kernel
def t37757 : CertTree := (.branch false t69676 [(2,t69677),(3,t69678),(5,t69679),(7,t69680)])
theorem t37757_ok : checkTreeNode 11 72 8 [5,2,0,0,1,0,4,0,6,3] [] [] t37757 = true := by
  dsimp only [t37757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69676_ok,t69677_ok,t69678_ok,t69679_ok,t69680_ok]
  decide +kernel
def t37756 : CertTree := (.branch false t69671 [(2,t69672),(3,t69673),(5,t69674),(8,t69675)])
theorem t37756_ok : checkTreeNode 11 72 8 [5,2,0,0,1,0,4,6,0,3] [] [] t37756 = true := by
  dsimp only [t37756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69671_ok,t69672_ok,t69673_ok,t69674_ok,t69675_ok]
  decide +kernel
def t37755 : CertTree := (.advance 1 3 t69670)
theorem t37755_ok : checkTreeNode 11 72 8 [5,2,6,0,1,0,4,0,0,3] [] [] t37755 = true := by
  dsimp only [t37755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69670_ok]
  decide +kernel
def t37754 : CertTree := (.advance 0 2 t69669)
theorem t37754_ok : checkTreeNode 11 72 8 [6,2,0,0,1,4,0,0,7,3] [] [] t37754 = true := by
  dsimp only [t37754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69669_ok]
  decide +kernel
def t37753 : CertTree := (.advance 0 2 t69668)
theorem t37753_ok : checkTreeNode 11 72 8 [6,2,0,0,1,4,0,7,0,3] [] [] t37753 = true := by
  dsimp only [t37753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69668_ok]
  decide +kernel
def t37752 : CertTree := (.dual 9998 [(526,p 0xaaa520e29061482913c618830c2),(1053,p 0x2a990838b1c318818c2),(1579,p 0x4a52)] [])
theorem t37752_ok : checkTreeNode 11 72 8 [6,2,0,0,1,4,7,0,0,3] [] [] t37752 = true := by
  decide +kernel
def t37751 : CertTree := (.conflictDup 0 2 3 5)
theorem t37751_ok : checkTreeNode 11 72 8 [6,2,0,7,1,4,0,0,0,3] [] [] t37751 = true := by
  decide +kernel
def t37750 : CertTree := (.dual 10003 [(667,p 0xaaa890730839468c41862082902),(1333,p 0x1544739c2908),(4667,p 0x9a239ce)] [])
theorem t37750_ok : checkTreeNode 11 72 8 [6,2,7,0,1,4,0,0,0,3] [] [] t37750 = true := by
  decide +kernel
def t37749 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t37749_ok : checkTreeNode 11 72 8 [6,2,0,0,1,4,0,0,0,3] [7] [] t37749 = true := by
  decide +kernel
def t37748 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t37748_ok : checkTreeNode 11 72 8 [0,2,4,0,1,0,0,5,7,3] [] [] t37748 = true := by
  decide +kernel
def t37747 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t37747_ok : checkTreeNode 11 72 8 [0,2,4,0,1,0,7,5,0,3] [] [] t37747 = true := by
  decide +kernel
def t37746 : CertTree := (.dual 9999 [(1111,p 0xa94941520e610728d18830a4109),(278,p 0x152928107387),(555,p 0x1529280e7387)] [])
theorem t37746_ok : checkTreeNode 11 72 8 [0,2,4,0,1,7,0,5,0,3] [] [] t37746 = true := by
  decide +kernel
def t37745 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t37745_ok : checkTreeNode 11 72 8 [0,2,4,7,1,0,0,5,0,3] [] [] t37745 = true := by
  decide +kernel
def t37744 : CertTree := (.branch false t69663 [(3,t69664),(5,t69665),(6,t69666),(8,t69667)])
theorem t37744_ok : checkTreeNode 11 72 8 [7,2,4,0,1,0,0,5,0,3] [] [] t37744 = true := by
  dsimp only [t37744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69663_ok,t69664_ok,t69665_ok,t69666_ok,t69667_ok]
  decide +kernel
def t37743 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t37743_ok : checkTreeNode 11 72 8 [0,2,4,0,1,0,0,5,0,3] [7] [] t37743 = true := by
  decide +kernel
def t37742 : CertTree := (.branch false t69658 [(0,t69659),(3,t69660),(5,t69661),(7,t69662)])
theorem t37742_ok : checkTreeNode 11 72 8 [0,2,4,0,1,0,5,0,7,3] [] [] t37742 = true := by
  dsimp only [t37742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69658_ok,t69659_ok,t69660_ok,t69661_ok,t69662_ok]
  decide +kernel
def t37741 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t37741_ok : checkTreeNode 11 72 8 [0,2,4,0,1,0,5,7,0,3] [] [] t37741 = true := by
  decide +kernel
def t37740 : CertTree := (.dual 10001 [(667,p 0xaaa520e210610828d14830a410b),(666,p 0x2aa92838b14830a4107),(1334,p 0xa908407),(666,p 0x3)] [])
theorem t37740_ok : checkTreeNode 11 72 8 [0,2,4,0,1,7,5,0,0,3] [] [] t37740 = true := by
  decide +kernel
def t37739 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t37739_ok : checkTreeNode 11 72 8 [0,2,4,7,1,0,5,0,0,3] [] [] t37739 = true := by
  decide +kernel
def t37738 : CertTree := (.branch false t69653 [(3,t69654),(5,t69655),(7,t69656),(8,t69657)])
theorem t37738_ok : checkTreeNode 11 72 8 [7,2,4,0,1,0,5,0,0,3] [] [] t37738 = true := by
  dsimp only [t37738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69653_ok,t69654_ok,t69655_ok,t69656_ok,t69657_ok]
  decide +kernel
def t37737 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t37737_ok : checkTreeNode 11 72 8 [0,2,4,0,1,0,5,0,0,3] [7] [] t37737 = true := by
  decide +kernel
def t37736 : CertTree := (.branch false t69647 [(3,t69648),(5,t69649),(6,t69650),(7,t69651),(8,t69652)])
theorem t37736_ok : checkTreeNode 11 72 8 [5,2,4,0,1,0,0,0,0,3] [] [] t37736 = true := by
  dsimp only [t37736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69647_ok,t69648_ok,t69649_ok,t69650_ok,t69651_ok,t69652_ok]
  decide +kernel
def t17759 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t17759_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,4,6,5,3] [] [] t17759 = true := by
  decide +kernel
def t17758 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t17758_ok : checkTreeNode 11 72 7 [0,2,0,0,1,6,4,0,5,3] [] [] t17758 = true := by
  decide +kernel
def t17757 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t17757_ok : checkTreeNode 11 72 7 [0,2,0,6,1,0,4,0,5,3] [] [] t17757 = true := by
  decide +kernel
def t17756 : CertTree := (.conflictDup 1 3 8 10)
theorem t17756_ok : checkTreeNode 11 72 7 [0,2,6,0,1,0,4,0,5,3] [] [] t17756 = true := by
  decide +kernel
def t17755 : CertTree := (.conflictDup 0 2 8 10)
theorem t17755_ok : checkTreeNode 11 72 7 [6,2,0,0,1,0,4,0,5,3] [] [] t17755 = true := by
  decide +kernel
def t17754 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17754_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,4,0,5,3] [6] [] t17754 = true := by
  decide +kernel
def t17753 : CertTree := (.advance 1 3 t37759)
theorem t17753_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,4,0,6,3] [] [] t17753 = true := by
  dsimp only [t17753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37759_ok]
  decide +kernel
def t17752 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t17752_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,4,6,0,3] [] [] t17752 = true := by
  decide +kernel
def t17751 : CertTree := (.conflictDup 1 3 4 6)
theorem t17751_ok : checkTreeNode 11 72 7 [0,2,5,0,1,6,4,0,0,3] [] [] t17751 = true := by
  decide +kernel
def t17750 : CertTree := (.conflictDup 1 3 3 5)
theorem t17750_ok : checkTreeNode 11 72 7 [0,2,5,6,1,0,4,0,0,3] [] [] t17750 = true := by
  decide +kernel
def t17749 : CertTree := (.advance 1 3 t37758)
theorem t17749_ok : checkTreeNode 11 72 7 [6,2,5,0,1,0,4,0,0,3] [] [] t17749 = true := by
  dsimp only [t17749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37758_ok]
  decide +kernel
def t17748 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t17748_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,4,0,0,3] [6] [] t17748 = true := by
  decide +kernel
def t17747 : CertTree := (.advance 0 2 t37757)
theorem t17747_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,4,0,6,3] [] [] t17747 = true := by
  dsimp only [t17747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37757_ok]
  decide +kernel
def t17746 : CertTree := (.advance 0 2 t37756)
theorem t17746_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,4,6,0,3] [] [] t17746 = true := by
  dsimp only [t17746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37756_ok]
  decide +kernel
def t17745 : CertTree := (.conflictDup 0 2 4 6)
theorem t17745_ok : checkTreeNode 11 72 7 [5,2,0,0,1,6,4,0,0,3] [] [] t17745 = true := by
  decide +kernel
def t17744 : CertTree := (.conflictDup 0 2 3 5)
theorem t17744_ok : checkTreeNode 11 72 7 [5,2,0,6,1,0,4,0,0,3] [] [] t17744 = true := by
  decide +kernel
def t17743 : CertTree := (.advance 0 2 t37755)
theorem t17743_ok : checkTreeNode 11 72 7 [5,2,6,0,1,0,4,0,0,3] [] [] t17743 = true := by
  dsimp only [t17743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37755_ok]
  decide +kernel
def t17742 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t17742_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,4,0,0,3] [6] [] t17742 = true := by
  decide +kernel
def t17741 : CertTree := (.dual 9999 [(571,p 0xaaa51cc28e51e68c310d),(858,p 0xa9e39cc1ce51a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t17741_ok : checkTreeNode 11 72 7 [0,2,0,0,1,4,0,0,6,3] [] [] t17741 = true := by
  decide +kernel
def t17740 : CertTree := (.dual 9998 [(714,p 0x1529282a51cc28e52268c310d),(1429,p 0x2929063185)] [])
theorem t17740_ok : checkTreeNode 11 72 7 [0,2,0,0,1,4,0,6,0,3] [] [] t17740 = true := by
  decide +kernel
def t17739 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t17739_ok : checkTreeNode 11 72 7 [0,2,0,0,1,4,6,0,0,3] [] [] t17739 = true := by
  decide +kernel
def t17738 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t17738_ok : checkTreeNode 11 72 7 [0,2,0,6,1,4,0,0,0,3] [] [] t17738 = true := by
  decide +kernel
def t17737 : CertTree := (.dual 9999 [(571,p 0x1555528e614728f18830c410d),(858,p 0x2aa9e39cc1ce50c4207),(285,p 0xa908405),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t17737_ok : checkTreeNode 11 72 7 [0,2,6,0,1,4,0,0,0,3] [] [] t17737 = true := by
  decide +kernel
def t17736 : CertTree := (.branch false t37749 [(2,t37750),(3,t37751),(6,t37752),(7,t37753),(8,t37754)])
theorem t17736_ok : checkTreeNode 11 72 7 [6,2,0,0,1,4,0,0,0,3] [] [] t17736 = true := by
  dsimp only [t17736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37749_ok,t37750_ok,t37751_ok,t37752_ok,t37753_ok,t37754_ok]
  decide +kernel
def t17735 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e68a310b),(2,p 0x2aaaa41cc1ce51a5883109),(2,p 0x1554f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t17735_ok : checkTreeNode 11 72 7 [0,2,0,0,1,4,0,0,0,3] [6] [] t17735 = true := by
  decide +kernel
def t17734 : CertTree := (.branch false t37743 [(0,t37744),(3,t37745),(5,t37746),(6,t37747),(8,t37748)])
theorem t17734_ok : checkTreeNode 11 72 7 [0,2,4,0,1,0,0,5,0,3] [] [] t17734 = true := by
  dsimp only [t17734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37743_ok,t37744_ok,t37745_ok,t37746_ok,t37747_ok,t37748_ok]
  decide +kernel
def t17733 : CertTree := (.branch false t37737 [(0,t37738),(3,t37739),(5,t37740),(7,t37741),(8,t37742)])
theorem t17733_ok : checkTreeNode 11 72 7 [0,2,4,0,1,0,5,0,0,3] [] [] t17733 = true := by
  dsimp only [t17733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37737_ok,t37738_ok,t37739_ok,t37740_ok,t37741_ok,t37742_ok]
  decide +kernel
def t17732 : CertTree := (.advance 0 2 t37736)
theorem t17732_ok : checkTreeNode 11 72 7 [5,2,4,0,1,0,0,0,0,3] [] [] t17732 = true := by
  dsimp only [t17732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37736_ok]
  decide +kernel
def t6335 : CertTree := (.branch false t17754 [(0,t17755),(2,t17756),(3,t17757),(5,t17758),(7,t17759)])
theorem t6335_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,4,0,5,3] [] [] t6335 = true := by
  dsimp only [t6335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17754_ok,t17755_ok,t17756_ok,t17757_ok,t17758_ok,t17759_ok]
  decide +kernel
def t6334 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6334_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,4,5,0,3] [] [] t6334 = true := by
  decide +kernel
def t6333 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t6333_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,4,0,0,3] [] [] t6333 = true := by
  decide +kernel
def t6332 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t6332_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,4,0,0,3] [] [] t6332 = true := by
  decide +kernel
def t6331 : CertTree := (.branch false t17748 [(0,t17749),(3,t17750),(5,t17751),(7,t17752),(8,t17753)])
theorem t6331_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,4,0,0,3] [] [] t6331 = true := by
  dsimp only [t6331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17748_ok,t17749_ok,t17750_ok,t17751_ok,t17752_ok,t17753_ok]
  decide +kernel
def t6330 : CertTree := (.branch false t17742 [(2,t17743),(3,t17744),(5,t17745),(7,t17746),(8,t17747)])
theorem t6330_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,4,0,0,3] [] [] t6330 = true := by
  dsimp only [t6330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17742_ok,t17743_ok,t17744_ok,t17745_ok,t17746_ok,t17747_ok]
  decide +kernel
def t6329 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t6329_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,4,0,0,3] [5] [] t6329 = true := by
  decide +kernel
def t6328 : CertTree := (.branch false t17735 [(0,t17736),(2,t17737),(3,t17738),(6,t17739),(7,t17740),(8,t17741)])
theorem t6328_ok : checkTreeNode 11 72 6 [0,2,0,0,1,4,0,0,0,3] [] [] t6328 = true := by
  dsimp only [t6328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17735_ok,t17736_ok,t17737_ok,t17738_ok,t17739_ok,t17740_ok,t17741_ok]
  decide +kernel
def t6327 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(1666,p 0x89e68c6285),(1667,p 0x3)] [])
theorem t6327_ok : checkTreeNode 11 72 6 [0,2,4,0,1,0,0,0,5,3] [] [] t6327 = true := by
  decide +kernel
def t6326 : CertTree := (.advance 1 3 t17734)
theorem t6326_ok : checkTreeNode 11 72 6 [0,2,4,0,1,0,0,5,0,3] [] [] t6326 = true := by
  dsimp only [t6326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17734_ok]
  decide +kernel
def t6325 : CertTree := (.advance 1 3 t17733)
theorem t6325_ok : checkTreeNode 11 72 6 [0,2,4,0,1,0,5,0,0,3] [] [] t6325 = true := by
  dsimp only [t6325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17733_ok]
  decide +kernel
def t6324 : CertTree := (.conflictDup 1 3 4 6)
theorem t6324_ok : checkTreeNode 11 72 6 [0,2,4,0,1,5,0,0,0,3] [] [] t6324 = true := by
  decide +kernel
def t6323 : CertTree := (.conflictDup 1 3 3 5)
theorem t6323_ok : checkTreeNode 11 72 6 [0,2,4,5,1,0,0,0,0,3] [] [] t6323 = true := by
  decide +kernel
def t6322 : CertTree := (.advance 1 3 t17732)
theorem t6322_ok : checkTreeNode 11 72 6 [5,2,4,0,1,0,0,0,0,3] [] [] t6322 = true := by
  dsimp only [t6322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17732_ok]
  decide +kernel
def t6321 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6321_ok : checkTreeNode 11 72 6 [0,2,4,0,1,0,0,0,0,3] [5] [] t6321 = true := by
  decide +kernel
def t1770 : CertTree := (.branch false t6329 [(0,t6330),(2,t6331),(3,t6332),(5,t6333),(7,t6334),(8,t6335)])
theorem t1770_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,4,0,0,3] [] [] t1770 = true := by
  dsimp only [t1770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6329_ok,t6330_ok,t6331_ok,t6332_ok,t6333_ok,t6334_ok,t6335_ok]
  decide +kernel
def t1769 : CertTree := (.advance 4 6 t6328)
theorem t1769_ok : checkTreeNode 11 72 5 [0,2,0,0,1,4,0,0,0,3] [] [] t1769 = true := by
  dsimp only [t1769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6328_ok]
  decide +kernel
def t1768 : CertTree := (.dual 10000 [(909,p 0x2aaaa890628731068c310b),(455,p 0x2a89e68c6285),(1363,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t1768_ok : checkTreeNode 11 72 5 [0,2,0,4,1,0,0,0,0,3] [] [] t1768 = true := by
  decide +kernel
def t1767 : CertTree := (.branch false t6321 [(0,t6322),(3,t6323),(5,t6324),(6,t6325),(7,t6326),(8,t6327)])
theorem t1767_ok : checkTreeNode 11 72 5 [0,2,4,0,1,0,0,0,0,3] [] [] t1767 = true := by
  dsimp only [t1767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6321_ok,t6322_ok,t6323_ok,t6324_ok,t6325_ok,t6326_ok,t6327_ok]
  decide +kernel
end Pure11L72
