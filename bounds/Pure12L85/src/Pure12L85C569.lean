import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204309 : CertTree := (.conflictDup 5 7 7 9)
theorem t204309_ok : checkTreeNode 12 85 15 [1,3,6,0,8,14,5,12,7,11,2] [] [] t204309 = true := by
  decide +kernel
def t204308 : CertTree := (.conflictDup 2 4 8 11)
theorem t204308_ok : checkTreeNode 12 85 15 [1,3,6,14,8,0,5,12,7,11,2] [] [] t204308 = true := by
  decide +kernel
def t204307 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204307_ok : checkTreeNode 12 85 15 [1,3,6,0,8,0,5,12,7,11,2] [14] [] t204307 = true := by
  decide +kernel
def t204306 : CertTree := (.conflictDup 4 6 8 11)
theorem t204306_ok : checkTreeNode 12 85 15 [1,3,6,0,7,14,5,12,8,11,2] [] [] t204306 = true := by
  decide +kernel
def t204305 : CertTree := (.conflictDup 3 5 8 11)
theorem t204305_ok : checkTreeNode 12 85 15 [1,3,6,14,7,0,5,12,8,11,2] [] [] t204305 = true := by
  decide +kernel
def t204304 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204304_ok : checkTreeNode 12 85 15 [1,3,6,0,7,0,5,12,8,11,2] [14] [] t204304 = true := by
  decide +kernel
def t192971 : CertTree := (.branch false t204307 [(3,t204308),(5,t204309)])
theorem t192971_ok : checkTreeNode 12 85 14 [1,3,6,0,8,0,5,12,7,11,2] [] [] t192971 = true := by
  dsimp only [t192971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204307_ok,t204308_ok,t204309_ok]
  decide +kernel
def t192970 : CertTree := (.conflictDup 4 6 8 11)
theorem t192970_ok : checkTreeNode 12 85 14 [1,3,6,0,8,13,5,11,7,12,2] [] [] t192970 = true := by
  decide +kernel
def t192969 : CertTree := (.conflictDup 3 5 8 11)
theorem t192969_ok : checkTreeNode 12 85 14 [1,3,6,13,8,0,5,11,7,12,2] [] [] t192969 = true := by
  decide +kernel
def t192968 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t192968_ok : checkTreeNode 12 85 14 [1,3,6,0,8,0,5,11,7,12,2] [13] [] t192968 = true := by
  decide +kernel
def t192967 : CertTree := (.conflictDup 4 6 8 10)
theorem t192967_ok : checkTreeNode 12 85 14 [1,3,6,0,8,12,5,11,7,13,2] [] [] t192967 = true := by
  decide +kernel
def t192966 : CertTree := (.conflictDup 0 4 6 9)
theorem t192966_ok : checkTreeNode 12 85 14 [1,3,6,13,8,12,5,11,7,0,2] [] [] t192966 = true := by
  decide +kernel
def t192965 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192965_ok : checkTreeNode 12 85 14 [1,3,6,0,8,12,5,11,7,0,2] [13] [] t192965 = true := by
  decide +kernel
def t192964 : CertTree := (.branch false t204304 [(3,t204305),(5,t204306)])
theorem t192964_ok : checkTreeNode 12 85 14 [1,3,6,0,7,0,5,12,8,11,2] [] [] t192964 = true := by
  dsimp only [t192964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204304_ok,t204305_ok,t204306_ok]
  decide +kernel
def t192963 : CertTree := (.conflictDup 4 6 8 10)
theorem t192963_ok : checkTreeNode 12 85 14 [1,3,6,0,7,13,5,11,8,12,2] [] [] t192963 = true := by
  decide +kernel
def t192962 : CertTree := (.conflictDup 1 4 8 11)
theorem t192962_ok : checkTreeNode 12 85 14 [1,3,6,13,7,0,5,11,8,12,2] [] [] t192962 = true := by
  decide +kernel
def t192961 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t192961_ok : checkTreeNode 12 85 14 [1,3,6,0,7,0,5,11,8,12,2] [13] [] t192961 = true := by
  decide +kernel
def t192960 : CertTree := (.conflictDup 4 6 6 8)
theorem t192960_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,5,13,8,12,2] [] [] t192960 = true := by
  decide +kernel
def t192959 : CertTree := (.conflictDup 1 4 8 11)
theorem t192959_ok : checkTreeNode 12 85 14 [1,3,6,13,7,11,5,0,8,12,2] [] [] t192959 = true := by
  decide +kernel
def t192958 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t192958_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,5,0,8,12,2] [13] [] t192958 = true := by
  decide +kernel
def t192957 : CertTree := (.conflictDup 4 7 8 11)
theorem t192957_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,5,12,8,13,2] [] [] t192957 = true := by
  decide +kernel
def t192956 : CertTree := (.conflictDup 3 5 7 9)
theorem t192956_ok : checkTreeNode 12 85 14 [1,3,6,13,7,11,5,12,8,0,2] [] [] t192956 = true := by
  decide +kernel
def t192955 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192955_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,5,12,8,0,2] [13] [] t192955 = true := by
  decide +kernel
def t169675 : CertTree := (.advance 9 11 t192971)
theorem t169675_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,5,12,7,11,2] [] [] t169675 = true := by
  dsimp only [t169675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192971_ok]
  decide +kernel
def t169674 : CertTree := (.conflictDup 4 6 8 11)
theorem t169674_ok : checkTreeNode 12 85 13 [1,3,6,0,8,12,5,0,7,11,2] [] [] t169674 = true := by
  decide +kernel
def t169673 : CertTree := (.conflictDup 3 5 8 11)
theorem t169673_ok : checkTreeNode 12 85 13 [1,3,6,12,8,0,5,0,7,11,2] [] [] t169673 = true := by
  decide +kernel
def t169672 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t169672_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,5,0,7,11,2] [12] [] t169672 = true := by
  decide +kernel
def t169671 : CertTree := (.branch false t192968 [(3,t192969),(5,t192970)])
theorem t169671_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,5,11,7,12,2] [] [] t169671 = true := by
  dsimp only [t169671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192968_ok,t192969_ok,t192970_ok]
  decide +kernel
def t169670 : CertTree := (.branch false t192965 [(3,t192966),(9,t192967)])
theorem t169670_ok : checkTreeNode 12 85 13 [1,3,6,0,8,12,5,11,7,0,2] [] [] t169670 = true := by
  dsimp only [t169670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192965_ok,t192966_ok,t192967_ok]
  decide +kernel
def t169669 : CertTree := (.conflictDup 2 4 7 9)
theorem t169669_ok : checkTreeNode 12 85 13 [1,3,6,12,8,0,5,11,7,0,2] [] [] t169669 = true := by
  decide +kernel
def t169668 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169668_ok : checkTreeNode 12 85 13 [1,3,6,0,8,0,5,11,7,0,2] [12] [] t169668 = true := by
  decide +kernel
def t169667 : CertTree := (.conflictDup 4 6 8 10)
theorem t169667_ok : checkTreeNode 12 85 13 [1,3,6,0,8,11,5,0,7,12,2] [] [] t169667 = true := by
  decide +kernel
def t169666 : CertTree := (.conflictDup 4 6 7 9)
theorem t169666_ok : checkTreeNode 12 85 13 [1,3,6,0,8,11,5,12,7,0,2] [] [] t169666 = true := by
  decide +kernel
def t169665 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t169665_ok : checkTreeNode 12 85 13 [1,3,6,12,8,11,5,0,7,0,2] [] [] t169665 = true := by
  decide +kernel
def t169664 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169664_ok : checkTreeNode 12 85 13 [1,3,6,0,8,11,5,0,7,0,2] [12] [] t169664 = true := by
  decide +kernel
def t169663 : CertTree := (.advance 9 11 t192964)
theorem t169663_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,5,12,8,11,2] [] [] t169663 = true := by
  dsimp only [t169663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192964_ok]
  decide +kernel
def t169662 : CertTree := (.conflictDup 4 6 8 10)
theorem t169662_ok : checkTreeNode 12 85 13 [1,3,6,0,7,12,5,0,8,11,2] [] [] t169662 = true := by
  decide +kernel
def t169661 : CertTree := (.conflictDup 1 4 8 11)
theorem t169661_ok : checkTreeNode 12 85 13 [1,3,6,12,7,0,5,0,8,11,2] [] [] t169661 = true := by
  decide +kernel
def t169660 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t169660_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,5,0,8,11,2] [12] [] t169660 = true := by
  decide +kernel
def t169659 : CertTree := (.branch false t192961 [(3,t192962),(5,t192963)])
theorem t169659_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,5,11,8,12,2] [] [] t169659 = true := by
  dsimp only [t169659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192961_ok,t192962_ok,t192963_ok]
  decide +kernel
def t169658 : CertTree := (.conflictDup 4 6 7 9)
theorem t169658_ok : checkTreeNode 12 85 13 [1,3,6,0,7,12,5,11,8,0,2] [] [] t169658 = true := by
  decide +kernel
def t169657 : CertTree := (.conflictDup 3 5 7 9)
theorem t169657_ok : checkTreeNode 12 85 13 [1,3,6,12,7,0,5,11,8,0,2] [] [] t169657 = true := by
  decide +kernel
def t169656 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169656_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,5,11,8,0,2] [12] [] t169656 = true := by
  decide +kernel
def t169655 : CertTree := (.branch false t192958 [(3,t192959),(7,t192960)])
theorem t169655_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,5,0,8,12,2] [] [] t169655 = true := by
  dsimp only [t169655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192958_ok,t192959_ok,t192960_ok]
  decide +kernel
def t169654 : CertTree := (.branch false t192955 [(3,t192956),(9,t192957)])
theorem t169654_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,5,12,8,0,2] [] [] t169654 = true := by
  dsimp only [t169654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192955_ok,t192956_ok,t192957_ok]
  decide +kernel
def t169653 : CertTree := (.conflictDup 2 4 4 6)
theorem t169653_ok : checkTreeNode 12 85 13 [1,3,6,12,7,11,5,0,8,0,2] [] [] t169653 = true := by
  decide +kernel
def t169652 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169652_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,5,0,8,0,2] [12] [] t169652 = true := by
  decide +kernel
def t169651 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t169651_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,5,8,11,12,2] [] [] t169651 = true := by
  decide +kernel
def t169650 : CertTree := (.conflictDup 4 6 7 9)
theorem t169650_ok : checkTreeNode 12 85 13 [1,3,6,0,7,12,5,8,11,0,2] [] [] t169650 = true := by
  decide +kernel
def t169649 : CertTree := (.conflictDup 3 5 7 9)
theorem t169649_ok : checkTreeNode 12 85 13 [1,3,6,12,7,0,5,8,11,0,2] [] [] t169649 = true := by
  decide +kernel
def t169648 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169648_ok : checkTreeNode 12 85 13 [1,3,6,0,7,0,5,8,11,0,2] [12] [] t169648 = true := by
  decide +kernel
def t134454 : CertTree := (.branch false t169672 [(3,t169673),(5,t169674),(7,t169675)])
theorem t134454_ok : checkTreeNode 12 85 12 [1,3,6,0,8,0,5,0,7,11,2] [] [] t134454 = true := by
  dsimp only [t134454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169672_ok,t169673_ok,t169674_ok,t169675_ok]
  decide +kernel
def t134453 : CertTree := (.branch false t169668 [(3,t169669),(5,t169670),(9,t169671)])
theorem t134453_ok : checkTreeNode 12 85 12 [1,3,6,0,8,0,5,11,7,0,2] [] [] t134453 = true := by
  dsimp only [t134453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169668_ok,t169669_ok,t169670_ok,t169671_ok]
  decide +kernel
def t134452 : CertTree := (.branch false t169664 [(3,t169665),(7,t169666),(9,t169667)])
theorem t134452_ok : checkTreeNode 12 85 12 [1,3,6,0,8,11,5,0,7,0,2] [] [] t134452 = true := by
  dsimp only [t134452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169664_ok,t169665_ok,t169666_ok,t169667_ok]
  decide +kernel
def t134451 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t134451_ok : checkTreeNode 12 85 12 [1,3,6,11,8,0,5,0,7,0,2] [] [] t134451 = true := by
  decide +kernel
def t134450 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t134450_ok : checkTreeNode 12 85 12 [1,3,6,0,8,0,5,0,7,0,2] [11] [] t134450 = true := by
  decide +kernel
def t134449 : CertTree := (.branch false t169660 [(3,t169661),(5,t169662),(7,t169663)])
theorem t134449_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,5,0,8,11,2] [] [] t134449 = true := by
  dsimp only [t134449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169660_ok,t169661_ok,t169662_ok,t169663_ok]
  decide +kernel
def t134448 : CertTree := (.branch false t169656 [(3,t169657),(5,t169658),(9,t169659)])
theorem t134448_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,5,11,8,0,2] [] [] t134448 = true := by
  dsimp only [t134448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169656_ok,t169657_ok,t169658_ok,t169659_ok]
  decide +kernel
def t134447 : CertTree := (.branch false t169652 [(3,t169653),(7,t169654),(9,t169655)])
theorem t134447_ok : checkTreeNode 12 85 12 [1,3,6,0,7,11,5,0,8,0,2] [] [] t134447 = true := by
  dsimp only [t134447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169652_ok,t169653_ok,t169654_ok,t169655_ok]
  decide +kernel
def t134446 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t134446_ok : checkTreeNode 12 85 12 [1,3,6,11,7,0,5,0,8,0,2] [] [] t134446 = true := by
  decide +kernel
def t134445 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t134445_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,5,0,8,0,2] [11] [] t134445 = true := by
  decide +kernel
def t134444 : CertTree := (.conflictDup 6 8 9 11)
theorem t134444_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,5,8,0,11,2] [] [] t134444 = true := by
  decide +kernel
def t134443 : CertTree := (.branch false t169648 [(3,t169649),(5,t169650),(9,t169651)])
theorem t134443_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,5,8,11,0,2] [] [] t134443 = true := by
  dsimp only [t134443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169648_ok,t169649_ok,t169650_ok,t169651_ok]
  decide +kernel
def t134442 : CertTree := (.dual 8 [(1,p 0x2eb92940949c58a41842082102),(2,p 0x5c94a42108)] [])
theorem t134442_ok : checkTreeNode 12 85 12 [1,3,6,0,7,11,5,8,0,0,2] [] [] t134442 = true := by
  decide +kernel
def t134441 : CertTree := (.dual 10001 [(241,p 0x2eb96940949c88e62873103986),(964,p 0x175cb4a04a4e4473143188),(60,p 0x175ca4a04a4e4473143188),(181,p 0xbae4a504473143188),(120,p 0x172d291e318a),(121,p 0x5c94a4398c)] [])
theorem t134441_ok : checkTreeNode 12 85 12 [1,3,6,11,7,0,5,8,0,0,2] [] [] t134441 = true := by
  decide +kernel
def t134440 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t134440_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,5,8,0,0,2] [11] [] t134440 = true := by
  decide +kernel
def t96159 : CertTree := (.branch false t134450 [(3,t134451),(5,t134452),(7,t134453),(9,t134454)])
theorem t96159_ok : checkTreeNode 12 85 11 [1,3,6,0,8,0,5,0,7,0,2] [] [] t96159 = true := by
  dsimp only [t96159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134450_ok,t134451_ok,t134452_ok,t134453_ok,t134454_ok]
  decide +kernel
def t96158 : CertTree := (.branch false t134445 [(3,t134446),(5,t134447),(7,t134448),(9,t134449)])
theorem t96158_ok : checkTreeNode 12 85 11 [1,3,6,0,7,0,5,0,8,0,2] [] [] t96158 = true := by
  dsimp only [t96158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134445_ok,t134446_ok,t134447_ok,t134448_ok,t134449_ok]
  decide +kernel
def t96157 : CertTree := (.branch false t134440 [(3,t134441),(5,t134442),(8,t134443),(9,t134444)])
theorem t96157_ok : checkTreeNode 12 85 11 [1,3,6,0,7,0,5,8,0,0,2] [] [] t96157 = true := by
  dsimp only [t96157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134440_ok,t134441_ok,t134442_ok,t134443_ok,t134444_ok]
  decide +kernel
def t58770 : CertTree := (.advance 0 3 t96159)
theorem t58770_ok : checkTreeNode 12 85 10 [1,3,6,0,8,0,5,0,7,0,2] [] [] t58770 = true := by
  dsimp only [t58770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96159_ok]
  decide +kernel
def t58769 : CertTree := (.advance 0 3 t96158)
theorem t58769_ok : checkTreeNode 12 85 10 [1,3,6,0,7,0,5,0,8,0,2] [] [] t58769 = true := by
  dsimp only [t58769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96158_ok]
  decide +kernel
def t58768 : CertTree := (.advance 0 3 t96157)
theorem t58768_ok : checkTreeNode 12 85 10 [1,3,6,0,7,0,5,8,0,0,2] [] [] t58768 = true := by
  dsimp only [t58768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96157_ok]
  decide +kernel
def t31183 : CertTree := (.conflictDup 0 3 9 11)
theorem t31183_ok : checkTreeNode 12 85 9 [1,3,6,0,0,0,5,0,7,8,2] [] [] t31183 = true := by
  decide +kernel
def t31182 : CertTree := (.dual 10001 [(1667,p 0x5cb52489e58841842082102),(1666,p 0xb5286962108)] [])
theorem t31182_ok : checkTreeNode 12 85 9 [1,3,6,0,0,0,5,8,7,0,2] [] [] t31182 = true := by
  decide +kernel
def t31181 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(1666,p 0x5a942108162108),(1667,p 0x294a)] [])
theorem t31181_ok : checkTreeNode 12 85 9 [1,3,6,0,0,8,5,0,7,0,2] [] [] t31181 = true := by
  decide +kernel
def t31180 : CertTree := (.advance 1 3 t58770)
theorem t31180_ok : checkTreeNode 12 85 9 [1,3,6,0,8,0,5,0,7,0,2] [] [] t31180 = true := by
  dsimp only [t31180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58770_ok]
  decide +kernel
def t31179 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t31179_ok : checkTreeNode 12 85 9 [1,3,6,8,0,0,5,0,7,0,2] [] [] t31179 = true := by
  decide +kernel
def t31178 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t31178_ok : checkTreeNode 12 85 9 [1,3,6,0,0,0,5,0,7,0,2] [8] [] t31178 = true := by
  decide +kernel
def t31177 : CertTree := (.conflictDup 0 3 9 11)
theorem t31177_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,5,0,0,8,2] [] [] t31177 = true := by
  decide +kernel
def t31176 : CertTree := (.advance 1 3 t58769)
theorem t31176_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,5,0,8,0,2] [] [] t31176 = true := by
  dsimp only [t31176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58769_ok]
  decide +kernel
def t31175 : CertTree := (.advance 1 3 t58768)
theorem t31175_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,5,8,0,0,2] [] [] t31175 = true := by
  dsimp only [t31175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58768_ok]
  decide +kernel
def t31174 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(3461,p 0x174c84202108),(1539,p 0x264210)] [])
theorem t31174_ok : checkTreeNode 12 85 9 [1,3,6,0,7,8,5,0,0,0,2] [] [] t31174 = true := by
  decide +kernel
def t31173 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t31173_ok : checkTreeNode 12 85 9 [1,3,6,8,7,0,5,0,0,0,2] [] [] t31173 = true := by
  decide +kernel
def t31172 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t31172_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,5,0,0,0,2] [8] [] t31172 = true := by
  decide +kernel
def t15581 : CertTree := (.conflictDup 1 3 9 11)
theorem t15581_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,5,0,0,7,2] [] [] t15581 = true := by
  decide +kernel
def t15580 : CertTree := (.branch false t31178 [(3,t31179),(4,t31180),(5,t31181),(7,t31182),(9,t31183)])
theorem t15580_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,5,0,7,0,2] [] [] t15580 = true := by
  dsimp only [t15580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31178_ok,t31179_ok,t31180_ok,t31181_ok,t31182_ok,t31183_ok]
  decide +kernel
def t15579 : CertTree := (.dual 1 [(1,p 0x5494a46962108)] [])
theorem t15579_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,5,7,0,0,2] [] [] t15579 = true := by
  decide +kernel
def t15578 : CertTree := (.dual 1 [(1,p 0x5532108162108)] [])
theorem t15578_ok : checkTreeNode 12 85 8 [1,3,6,0,0,7,5,0,0,0,2] [] [] t15578 = true := by
  decide +kernel
def t15577 : CertTree := (.branch false t31172 [(3,t31173),(5,t31174),(7,t31175),(8,t31176),(9,t31177)])
theorem t15577_ok : checkTreeNode 12 85 8 [1,3,6,0,7,0,5,0,0,0,2] [] [] t15577 = true := by
  dsimp only [t15577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31172_ok,t31173_ok,t31174_ok,t31175_ok,t31176_ok,t31177_ok]
  decide +kernel
def t15576 : CertTree := (.dual 10000 [(294,p 0x2ebae5a0e4d11ca40c51852882942),(294,p 0x2ebae5a0e4d11ca40a51852882942),(294,p 0x5d74c841c89a2948),(883,p 0x5d744841c79a2948),(294,p 0x174d121071e294a)] [])
theorem t15576_ok : checkTreeNode 12 85 8 [1,3,6,7,0,0,5,0,0,0,2] [] [] t15576 = true := by
  decide +kernel
def t15575 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a278c41852082902),(1,p 0x5d75c941c89e68a41842082102),(2,p 0x5d75c841c89e68841842082102),(3,p 0x5d744841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t15575_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,5,0,0,0,2] [7] [] t15575 = true := by
  decide +kernel
def t7226 : CertTree := (.branch false t15575 [(3,t15576),(4,t15577),(5,t15578),(7,t15579),(8,t15580),(9,t15581)])
theorem t7226_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,5,0,0,0,2] [] [] t7226 = true := by
  dsimp only [t7226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15575_ok,t15576_ok,t15577_ok,t15578_ok,t15579_ok,t15580_ok,t15581_ok]
  decide +kernel
end Pure12L85
